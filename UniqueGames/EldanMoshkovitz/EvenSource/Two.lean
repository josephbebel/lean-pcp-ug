import UniqueGames.EldanMoshkovitz.FixedDegree.Four

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Even source degree, target level two: the coefficient square

Part of the lower-leakage estimate in §6 of Eldan–Moshkovitz (ECCC TR20-093).  Let `A` be a
co-isometry whose row space is the hyperplane normal to a unit vector `θ`.  For source degree
`2*s+4`, two Gaussian integrations by parts in the target-level-two Hermite coefficient of
`(f^{=2s+4})|_V` expose two contraction slots and leave the even normal residual of length
`2*s+2`, a product of `θ`-coordinates.  The sum over `(I,p,q)` (source tuple and the two
contracted slots) is reindexed by inserting the two target indices into a residual tuple, and the
inserted tuple is transported to a canonical path with the target indices in front.  The main
result, `norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal`, is the exact
target-level-two square; no source coefficient or frequency is expanded.

`UniqueGames.EldanMoshkovitz.EvenSource.TwoSphere` bounds the frame average of this square,
keeping the residual sum through Cauchy--Schwarz before applying the sphere fourth-moment and
diagonal-trace identities.
-/

/-- The two contracted indices of a source tuple: `I p`, then entry `q` of `I` with slot `p`
removed. -/
def evenTwoPathIndex {n s : ℕ}
    (I : Fin (2 * s + 4) → Fin n) (p : Fin (2 * s + 4))
    (q : Fin (2 * s + 3)) : Fin 2 → Fin n :=
  Fin.cases (I p) (fun _ : Fin 1 => (Fin.removeNth p I) q)

/-- The residual tuple of length `2*s+2` left after removing slots `p` and then `q` from `I`. -/
def evenTwoResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 4) → Fin n) (p : Fin (2 * s + 4))
    (q : Fin (2 * s + 3)) : Fin (2 * s + 2) → Fin n :=
  Fin.removeNth q (Fin.removeNth p I)

/-- The target-level-two coefficient tensor before projection: at the target path `K`, the sum
over source tuples `I` and contracted slots `p, q` whose contracted indices equal `K`, of
`b I` times the normal Hermite constant and the residual pair product built from `pm`. -/
def evenTwoPathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 2 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 4) → Fin n, ∑ p : Fin (2 * s + 4),
    ∑ q : Fin (2 * s + 3),
      b I * normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm (evenTwoResidualIndex I p q) *
          (if evenTwoPathIndex I p q = K then 1 else 0)

/-- The source tuple obtained by inserting `K 1` at slot `q` of `R`, then `K 0` at slot `p`; the
inverse of the pair (`evenTwoPathIndex`, `evenTwoResidualIndex`). -/
def evenTwoInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
    (K : Fin 2 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    Fin (2 * s + 4) → Fin n :=
  p.insertNth (K 0) (q.insertNth (K 1) R)

lemma evenTwoInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
    (K : Fin 2 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenTwoPathIndex (evenTwoInsertedPath p q K R) p q = K := by
  funext j
  fin_cases j
  · simp [evenTwoPathIndex, evenTwoInsertedPath]
  · simp [evenTwoPathIndex, evenTwoInsertedPath]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]

lemma evenTwoInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
    (K : Fin 2 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenTwoResidualIndex (evenTwoInsertedPath p q K R) p q = R := by
  simp [evenTwoResidualIndex, evenTwoInsertedPath]

lemma evenTwoPathAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 2 → Fin n) :
    evenTwoPathAggregate b pm K =
      ∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3),
        ∑ R : Fin (2 * s + 2) → Fin n,
          b (evenTwoInsertedPath p q K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold evenTwoPathAggregate
  have hsum (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
      (F : (Fin (2 * s + 4) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 4) → Fin n,
        F I * (if evenTwoPathIndex I p q = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (evenTwoInsertedPath p q K R) := by
    let t : Finset (Fin (2 * s + 4) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 4) → Fin n)).filter
        (fun I => evenTwoPathIndex I p q = K)
    have hfilter :
        (∑ I ∈ t, F I) =
          ∑ I : Fin (2 * s + 4) → Fin n,
            F I * (if evenTwoPathIndex I p q = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : evenTwoPathIndex I p q = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (evenTwoInsertedPath p q K R)) = ∑ I ∈ t, F I := by
      refine Finset.sum_bij
        (fun R _ => evenTwoInsertedPath p q K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [t, evenTwoInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have h := congrArg
          (fun I => evenTwoResidualIndex I p q) h
        simpa [evenTwoInsertedPath_residual] using h
      · intro I hI
        refine ⟨evenTwoResidualIndex I p q, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 2)
          simpa [evenTwoPathIndex, evenTwoInsertedPath] using h0.symm
        · have h1 := congrFun hpath (1 : Fin 2)
          have hpath1 :
              evenTwoPathIndex I p q 1 = (Fin.removeNth p I) q := by
            simp only [evenTwoPathIndex]
            rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl,
              Fin.cases_succ]
          rw [hpath1] at h1
          apply (Fin.insertNth_eq_iff).2
          constructor
          · exact h1.symm
          · simp [evenTwoResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 4) → Fin n, ∑ p : Fin (2 * s + 4),
        ∑ q : Fin (2 * s + 3),
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm (evenTwoResidualIndex I p q) *
              (if evenTwoPathIndex I p q = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3),
        ∑ I : Fin (2 * s + 4) → Fin n,
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm (evenTwoResidualIndex I p q) *
              (if evenTwoPathIndex I p q = K then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3),
        ∑ R : Fin (2 * s + 2) → Fin n,
          b (evenTwoInsertedPath p q K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [hsum p q (fun I =>
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm (evenTwoResidualIndex I p q))]
        apply Finset.sum_congr rfl
        intro R hR
        rw [evenTwoInsertedPath_residual]
        ring

lemma evenTwo_comp_insertNth {α β : Type*} {n : ℕ} (f : α → β)
    (p : Fin (n + 1)) (x : α) (g : Fin n → α) :
    f ∘ (Fin.insertNth p x g) = Fin.insertNth p (f x) (f ∘ g) := by
  funext j
  induction j using Fin.succAboveCases p with
  | x => simp [Function.comp_apply]
  | p j => simp [Function.comp_apply]

/-- The embedding of the residual slots as the last `2*s+2` slots of `Fin (2*s+4)`. -/
def evenTwoTailSlotGeneral {s : ℕ} : Fin (2 * s + 2) → Fin (2 * s + 4) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 2 j)

/-- The slot permutation sending `p` to `0`, `q` (among the remaining slots) to `1`, and the
residual slots to the tail; `evenTwoInsertedPath` is `evenTwoCanonicalPath` composed with it. -/
def evenTwoTransportSlotGeneral {s : ℕ} (p : Fin (2 * s + 4))
    (q : Fin (2 * s + 3)) : Fin (2 * s + 4) → Fin (2 * s + 4) :=
  @Fin.insertNth (2 * s + 3) (fun _ : Fin (2 * s + 4) => Fin (2 * s + 4)) p
    (0 : Fin (2 * s + 4))
    (@Fin.insertNth (2 * s + 2) (fun _ : Fin (2 * s + 3) => Fin (2 * s + 4)) q
      (1 : Fin (2 * s + 4)) (evenTwoTailSlotGeneral (s := s)))

/-- The canonical inserted path: the two target indices `K 0, K 1` in front, followed by `R`. -/
def evenTwoCanonicalPath {n s : ℕ} (K : Fin 2 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 4) → Fin n :=
  (0 : Fin (2 * s + 4)).insertNth (K 0)
    ((0 : Fin (2 * s + 3)).insertNth (K 1) R)

lemma evenTwoTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3)) :
    Function.Injective (evenTwoTransportSlotGeneral p q) := by
  have htail : Function.Injective (evenTwoTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [evenTwoTailSlotGeneral] using hv
  have htail_ne_one (j : Fin (2 * s + 2)) :
      evenTwoTailSlotGeneral (s := s) j ≠ (1 : Fin (2 * s + 4)) := by
    intro h
    have hv := congrArg Fin.val h
    simp [evenTwoTailSlotGeneral] at hv
  have hinner : Function.Injective
      (q.insertNth (1 : Fin (2 * s + 4))
        (evenTwoTailSlotGeneral (s := s))) :=
    insertNth_injective_of_injective q 1
      (evenTwoTailSlotGeneral (s := s)) htail htail_ne_one
  have hinner_ne_zero (j : Fin (2 * s + 3)) :
      @Fin.insertNth (2 * s + 2)
        (fun _ : Fin (2 * s + 3) => Fin (2 * s + 4)) q
        (1 : Fin (2 * s + 4)) (evenTwoTailSlotGeneral (s := s)) j ≠
        (0 : Fin (2 * s + 4)) := by
    induction j using Fin.succAboveCases q with
    | x =>
        intro h
        have hv := congrArg Fin.val h
        norm_num at hv
    | p j =>
        intro h
        have hv := congrArg Fin.val h
        norm_num [evenTwoTailSlotGeneral, Fin.natAdd] at hv
  exact insertNth_injective_of_injective p 0
    (q.insertNth (1 : Fin (2 * s + 4))
      (evenTwoTailSlotGeneral (s := s))) hinner hinner_ne_zero

lemma evenTwoInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
    (K : Fin 2 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenTwoInsertedPath p q K R =
      evenTwoCanonicalPath K R ∘ evenTwoTransportSlotGeneral p q := by
  let S : Fin (2 * s + 4) → Fin n := evenTwoCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, evenTwoCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, evenTwoCanonicalPath]
  have htail_index (j : Fin (2 * s + 2)) :
      evenTwoTailSlotGeneral (s := s) j = Fin.succ (Fin.succ j) := by
    apply Fin.ext
    simp [evenTwoTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ evenTwoTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, evenTwoCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (evenTwoTailSlotGeneral (s := s)))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (evenTwoTailSlotGeneral (s := s))
  calc
    evenTwoInsertedPath p q K R =
        p.insertNth (S 0)
          (q.insertNth (S 1) (S ∘ evenTwoTailSlotGeneral (s := s))) := by
            simp [evenTwoInsertedPath, h0, h1, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (evenTwoTailSlotGeneral (s := s))) := by
          rw [hcomp1, hcomp2]
    _ = evenTwoCanonicalPath K R ∘ evenTwoTransportSlotGeneral p q := by
          rfl

lemma barycenter_evenTwoInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3))
    (K : Fin 2 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 4) f (evenTwoInsertedPath p q K R) =
      barycenter (2 * s + 4) f (evenTwoCanonicalPath K R) := by
  rw [evenTwoInsertedPath_eq_canonical_comp]
  simpa [evenTwoTransportSlotGeneral,
    evenTwoTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (evenTwoTransportSlotGeneral p q)
        (Finite.injective_iff_bijective.1
          (evenTwoTransportSlotGeneral_injective p q)))
      f (evenTwoCanonicalPath K R))

lemma evenTwoPathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 2 → Fin n) :
    evenTwoPathAggregate (barycenter (2 * s + 4) f) pm K =
      ((2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 4) f (evenTwoCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [evenTwoPathAggregate_eq_inserted]
  simp_rw [barycenter_evenTwoInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 4) f (evenTwoCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3),
      ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 4) * (2 * s + 3) : ℝ) * ∑ R, F R
  calc
    (∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3),
        ∑ R : Fin (2 * s + 2) → Fin n, F R) =
      ∑ p : Fin (2 * s + 4), ∑ R : Fin (2 * s + 2) → Fin n,
        ∑ q : Fin (2 * s + 3), F R := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_comm]
    _ = ∑ R : Fin (2 * s + 2) → Fin n, ∑ p : Fin (2 * s + 4),
        ∑ q : Fin (2 * s + 3), F R := by
          rw [Finset.sum_comm]
    _ = ((2 * s + 4) * (2 * s + 3) : ℝ) * ∑ R, F R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          push_cast
          ring

lemma evenTwoPathAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (J : Fin 2 → Fin m) :
    ∑ I : Fin (2 * s + 4) → Fin n, b I *
        (∑ p : Fin (2 * s + 4), A (J 0) (I p) *
          (∑ q : Fin (2 * s + 3),
            A (J 1) ((Fin.removeNth p I) q) *
              (normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1)
                  (A.transpose * A) (evenTwoResidualIndex I p q)))) =
      applyRectTensor A
        (evenTwoPathAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor evenTwoPathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 2 → Fin n) → (Fin (2 * s + 4) → Fin n) →
      Fin (2 * s + 4) → Fin (2 * s + 3) → ℝ :=
    fun K I p q =>
      (b I * normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1)
          (A.transpose * A) (evenTwoResidualIndex I p q) *
        (if evenTwoPathIndex I p q = K then 1 else 0)) *
        ∏ j : Fin 2, A (J j) (K j)
  change _ = ∑ K : Fin 2 → Fin n, ∑ I, ∑ p, ∑ q, G K I p q
  have hswap :
      (∑ K : Fin 2 → Fin n, ∑ I : Fin (2 * s + 4) → Fin n,
        ∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3), G K I p q) =
        ∑ I : Fin (2 * s + 4) → Fin n, ∑ p : Fin (2 * s + 4),
          ∑ q : Fin (2 * s + 3), ∑ K : Fin 2 → Fin n, G K I p q := by
    calc
      _ = ∑ I : Fin (2 * s + 4) → Fin n, ∑ K : Fin 2 → Fin n,
          ∑ p : Fin (2 * s + 4), ∑ q : Fin (2 * s + 3), G K I p q := by
            rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 4) → Fin n, ∑ p : Fin (2 * s + 4),
          ∑ K : Fin 2 → Fin n, ∑ q : Fin (2 * s + 3), G K I p q := by
            apply Finset.sum_congr rfl
            intro I hI
            rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 4) → Fin n, ∑ p : Fin (2 * s + 4),
          ∑ q : Fin (2 * s + 3), ∑ K : Fin 2 → Fin n, G K I p q := by
            apply Finset.sum_congr rfl
            intro I hI
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hpath :
      ∑ K : Fin 2 → Fin n, G K I p q =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1)
            (A.transpose * A) (evenTwoResidualIndex I p q)) *
          ∏ j : Fin 2, A (J j) (evenTwoPathIndex I p q j) := by
    dsimp [G]
    calc
      _ = ∑ K : Fin 2 → Fin n,
          ((b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1)
                (A.transpose * A) (evenTwoResidualIndex I p q)) *
            (if evenTwoPathIndex I p q = K then 1 else 0)) *
              ∏ j : Fin 2, A (J j) (K j) := by rfl
      _ = _ := by
        rw [Finset.sum_eq_single (evenTwoPathIndex I p q)]
        · simp
        · intro K hK hne
          have hne' : evenTwoPathIndex I p q ≠ K := by
            intro h
            exact hne h.symm
          simp [hne']
        · simp
  rw [hpath]
  have hpath0 :
      evenTwoPathIndex I p q 0 = I p := by
    simp [evenTwoPathIndex]
  have hpath1 :
      evenTwoPathIndex I p q (1 : Fin 2) = (Fin.removeNth p I) q := by
    simp only [evenTwoPathIndex]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
  simp only [Fin.prod_univ_succ]
  rw [hpath0]
  have hpath1' :
      evenTwoPathIndex I p q (Fin.succ (0 : Fin 1)) = (Fin.removeNth p I) q := by
    change evenTwoPathIndex I p q (1 : Fin 2) = (Fin.removeNth p I) q
    exact hpath1
  rw [hpath1']
  simp only [Fin.prod_univ_zero]
  have hJ1 : J (Fin.succ (0 : Fin 1)) = J (1 : Fin 2) := by rfl
  rw [hJ1]
  ring

lemma barycenter_two_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b : Fin m) :
    barycenter 2
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 4) f)))
        (pairIndexTwo a b) =
      (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 4) → Fin n, barycenter (2 * s + 4) f I *
          (∑ p : Fin (2 * s + 4), A b (I p) *
            (∑ q : Fin (2 * s + 3),
              A a ((Fin.removeNth p I) q) *
                (normalEvenHermiteCoeff (s + 1) *
                  ∏ j : Fin (2 * s + 2), θ
                    ((Fin.removeNth q (Fin.removeNth p I)) j)))) := by
  have hpoly_mem : ∀ (k : ℕ) (J : Fin k → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro k J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 4) f)) y *
          hermiteTensorEntry y (pairIndexTwo a b)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 4) → Fin n, barycenter (2 * s + 4) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (pairIndexTwo a b))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (2 * s + 4) f))
        (embed A y) * hermiteTensorEntry y (pairIndexTwo a b) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (2 * s + 4) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hIBP (I : Fin (2 * s + 4) → Fin n) :
        ∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (pairIndexTwo a b)
              ∂(_root_.gaussianPi m) =
          ∫ y : Fin m → ℝ,
            gradient' (fun z : Fin m → ℝ =>
              gradient' (fun w : Fin m → ℝ =>
                hermiteTensorEntry (embed A w) I) z b) y a
              ∂(_root_.gaussianPi m) := by
      change
        (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) I *
            hermiteTensorEntry y (Fin.cases a (fun _ : Fin 1 => b))
            ∂(_root_.gaussianPi m)) = _
      exact integral_hermiteTensorEntry_restrict_mul_two_pair_gaussianIBP_second
        (A := A) (I := I) (k := 2 * s + 2) (a := a) (b := b)
    simp_rw [hIBP]
    simp_rw [gradient_gradient_hermiteTensorEntry_restrict (k := 2 * s + 2)]
    have hsumint (I : Fin (2 * s + 4) → Fin n) :
        (∫ y : Fin m → ℝ,
          ∑ p : Fin (2 * s + 4),
            A b (I p) *
              ∑ q : Fin (2 * s + 3),
                A a ((Fin.removeNth p I) q) *
                  hermiteTensorEntry (embed A y)
                    (Fin.removeNth q (Fin.removeNth p I))
          ∂(_root_.gaussianPi m)) =
        ∑ p : Fin (2 * s + 4),
          ∫ y : Fin m → ℝ,
            A b (I p) *
              ∑ q : Fin (2 * s + 3),
                A a ((Fin.removeNth p I) q) *
                  hermiteTensorEntry (embed A y)
                    (Fin.removeNth q (Fin.removeNth p I))
            ∂(_root_.gaussianPi m) := by
      apply MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin (2 * s + 4)))
      intro p hp
      have hqint : ∀ q : Fin (2 * s + 3),
          Integrable (fun y : Fin m → ℝ =>
            A a ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth q (Fin.removeNth p I)))
            (_root_.gaussianPi m) := by
        intro q
        exact (hpoly_mem (2 * s + 2)
          (Fin.removeNth q (Fin.removeNth p I))).integrable (by norm_num) |>.const_mul _
      have hqsum : Integrable (fun y : Fin m → ℝ =>
          ∑ q : Fin (2 * s + 3),
            A a ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth q (Fin.removeNth p I)))
          (_root_.gaussianPi m) := by
        apply MeasureTheory.integrable_finsetSum Finset.univ
        intro q hq
        exact hqint q
      exact hqsum.const_mul _
    simp_rw [hsumint]
    simp_rw [integral_const_mul]
    have hqIntegral (I : Fin (2 * s + 4) → Fin n)
        (p : Fin (2 * s + 4)) :
        (∫ y : Fin m → ℝ,
          ∑ q : Fin (2 * s + 3),
            A a ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth q (Fin.removeNth p I))
          ∂(_root_.gaussianPi m)) =
        ∑ q : Fin (2 * s + 3),
          ∫ y : Fin m → ℝ,
            A a ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth q (Fin.removeNth p I))
            ∂(_root_.gaussianPi m) := by
      apply MeasureTheory.integral_finsetSum Finset.univ
      intro q hq
      exact (hpoly_mem (2 * s + 2)
        (Fin.removeNth q (Fin.removeNth p I))).integrable (by norm_num) |>.const_mul _
    simp_rw [hqIntegral]
    simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ (s + 1)]
    rfl
  · intro I hI
    simpa [hermiteTensorEntry, mul_assoc] using
      (((hpoly_mem (2 * s + 4) I).integrable_mul
        (hermiteMulti_memLp_two_gaussianPi (n := m)
          (multIdx (pairIndexTwo a b)))).const_mul
            (barycenter (2 * s + 4) f I))

/-- The exact target-level-two square of the restricted degree-`2*s+4` part, for a co-isometry
`A` normal to the unit vector `θ`: `‖((f^{=2s+4})|_V)^{=2}‖²` equals half the sum over target
pairs `(a, b)` of the squared two-slot contraction of the barycenter `b_{2s+4}(f)` against the rows
of `A`, weighted by the normal Hermite constant and the residual `θ`-product. -/
lemma norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2 =
      (2 : ℝ)⁻¹ *
        ∑ a : Fin m, ∑ b : Fin m,
          ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 4) → Fin n, barycenter (2 * s + 4) f I *
              (∑ p : Fin (2 * s + 4), A b (I p) *
                (∑ q : Fin (2 * s + 3),
                  A a ((Fin.removeNth p I) q) *
                    (normalEvenHermiteCoeff (s + 1) *
                      ∏ j : Fin (2 * s + 2), θ
                        ((Fin.removeNth q (Fin.removeNth p I)) j))))) ^ 2 := by
  rw [norm_sq_levelProjL2_two_mvL2_eq_half_sum_barycenter]
  simp only [twoLowerMatrix]
  apply congrArg (fun z : ℝ => (2 : ℝ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [barycenter_two_restrictPoly_levelTruncMv_even_of_normal
    hmn A hA hθ hAθ f a b]

end
