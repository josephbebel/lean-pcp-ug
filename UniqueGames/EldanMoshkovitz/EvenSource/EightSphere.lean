import UniqueGames.EldanMoshkovitz.EvenSource.EightContraction
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere

/-!
# Target level eight on the sphere, source degree `2s + 10`

Eldan–Moshkovitz (ECCC TR20-093), §6, source degree `2s + 10`, target level eight. This file
transports the frame average of the squared level-eight projection of the restricted
truncation to a spherical average of `targetEightProjectionForm`
(`lintegral_levelProjL2_eight_even_frame_eq_sphere`) and bounds it there, giving
`lintegral_levelProjL2_eight_even_frame_le`: the frame average is at most
`targetEightSphereLowerConst t / (n (n + 2)) · ‖f‖₂²`. The eight target coordinates are kept as one
eight-slot index, and the residual source tuple enters through the pair product.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The eight entries of `I : Fin (2s+10) → Fin n` selected by successively removing positions
`p, q, …, x`, as an eight-slot target index. -/
def targetEightPathIndex {n s : ℕ}
    (I : Fin (2 * s + 10) → Fin n) (p : Fin (2 * s + 10))
    (q : Fin (2 * s + 9)) (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3)) : Fin 8 → Fin n :=
  targetEightIndex (I p)
    ((Fin.removeNth p I) q)
    ((Fin.removeNth q (Fin.removeNth p I)) r)
    ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t)
    ((Fin.removeNth t
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u)
    ((Fin.removeNth u
      (Fin.removeNth t
        (Fin.removeNth r
          (Fin.removeNth q (Fin.removeNth p I))))) v)
    ((Fin.removeNth v
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r
            (Fin.removeNth q (Fin.removeNth p I)))))) w)
    ((Fin.removeNth w
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r
              (Fin.removeNth q (Fin.removeNth p I))))))) x)

/-- The eight-slot aggregate at a target tuple `K`: the sum over all `I` and position choices
`p, …, x` of `b I` times the normal Hermite coefficient and the pair product of the residual
tuple, restricted to terms whose eight selected entries equal `K`. -/
def targetEightPathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 8 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
    ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
      ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
        ∑ v : Fin (2 * s + 5), ∑ w : Fin (2 * s + 4),
          ∑ x : Fin (2 * s + 3),
            b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm
                (targetEightResidualIndex I p q r t u v w x) *
              (if targetEightPathIndex I p q r t u v w x = K then 1 else 0)

/-- The tuple of length `2s + 10` obtained from a residual tuple `R` by inserting the entries of `K`
at the positions `x, w, …, p` (innermost first). -/
def targetEightInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    Fin (2 * s + 10) → Fin n :=
  p.insertNth (K 0)
    (q.insertNth (K 1)
      (r.insertNth (K 2)
        (t.insertNth (K 3)
          (u.insertNth (K 4)
            (v.insertNth (K 5)
              (w.insertNth (K 6)
                (x.insertNth (K 7) R)))))))

lemma targetEightInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    targetEightPathIndex (targetEightInsertedPath p q r t u v w x K R)
      p q r t u v w x = K := by
  funext j
  fin_cases j <;>
    simp [targetEightPathIndex, targetEightInsertedPath] <;> rfl

lemma targetEightInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    targetEightResidualIndex (targetEightInsertedPath p q r t u v w x K R)
      p q r t u v w x = R := by
  simp [targetEightResidualIndex, targetEightInsertedPath]

lemma targetEightInsertedPath_reconstruct {n s : ℕ}
    (I : Fin (2 * s + 10) → Fin n)
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n)
    (hpath : targetEightPathIndex I p q r t u v w x = K) :
    targetEightInsertedPath p q r t u v w x K
        (targetEightResidualIndex I p q r t u v w x) = I := by
  apply (Fin.insertNth_eq_iff).2
  constructor
  · have h0 := congrFun hpath (0 : Fin 8)
    simpa [targetEightPathIndex, targetEightIndex, targetSevenIndex,
      targetEightInsertedPath] using h0.symm
  · apply (Fin.insertNth_eq_iff).2
    constructor
    · have h1 := congrFun hpath (1 : Fin 8)
      have hpath1 :
          targetEightPathIndex I p q r t u v w x 1 =
            (Fin.removeNth p I) q := by
        simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
        rw [show (1 : Fin 8) = Fin.succ (0 : Fin 7) by rfl,
          Fin.cases_succ]
        rfl
      rw [hpath1] at h1
      exact h1.symm
    · apply (Fin.insertNth_eq_iff).2
      constructor
      · have h2 := congrFun hpath (2 : Fin 8)
        have hpath2 :
            targetEightPathIndex I p q r t u v w x 2 =
              (Fin.removeNth q (Fin.removeNth p I)) r := by
          simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
          rw [show (2 : Fin 8) = Fin.succ (1 : Fin 7) by rfl,
            Fin.cases_succ]
          rw [show (1 : Fin 7) = Fin.succ (0 : Fin 6) by rfl,
            Fin.cases_succ]
          rfl
        rw [hpath2] at h2
        exact h2.symm
      · apply (Fin.insertNth_eq_iff).2
        constructor
        · have h3 := congrFun hpath (3 : Fin 8)
          have hpath3 :
              targetEightPathIndex I p q r t u v w x 3 =
                (Fin.removeNth r
                  (Fin.removeNth q (Fin.removeNth p I))) t := by
            simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
            rw [show (3 : Fin 8) = Fin.succ (2 : Fin 7) by rfl,
              Fin.cases_succ]
            rw [show (2 : Fin 7) = Fin.succ (1 : Fin 6) by rfl,
              Fin.cases_succ]
            rw [show (1 : Fin 6) = Fin.succ (0 : Fin 5) by rfl,
              Fin.cases_succ]
            rfl
          rw [hpath3] at h3
          exact h3.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h4 := congrFun hpath (4 : Fin 8)
            have hpath4 :
                targetEightPathIndex I p q r t u v w x 4 =
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I)))) u := by
              simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
              rw [show (4 : Fin 8) = Fin.succ (3 : Fin 7) by rfl,
                Fin.cases_succ]
              rw [show (3 : Fin 7) = Fin.succ (2 : Fin 6) by rfl,
                Fin.cases_succ]
              rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) by rfl,
                Fin.cases_succ]
              rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl,
                Fin.cases_succ]
              rfl
            rw [hpath4] at h4
            exact h4.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h5 := congrFun hpath (5 : Fin 8)
              have hpath5 :
                  targetEightPathIndex I p q r t u v w x 5 =
                    (Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))))) v := by
                simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
                rw [show (5 : Fin 8) = Fin.succ (4 : Fin 7) by rfl,
                  Fin.cases_succ]
                rw [show (4 : Fin 7) = Fin.succ (3 : Fin 6) by rfl,
                  Fin.cases_succ]
                rw [show (3 : Fin 6) = Fin.succ (2 : Fin 5) by rfl,
                  Fin.cases_succ]
                rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl,
                  Fin.cases_succ]
                rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl,
                  Fin.cases_succ]
                rfl
              rw [hpath5] at h5
              exact h5.symm
            · apply (Fin.insertNth_eq_iff).2
              constructor
              · have h6 := congrFun hpath (6 : Fin 8)
                have hpath6 :
                    targetEightPathIndex I p q r t u v w x 6 =
                      (Fin.removeNth v
                        (Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q
                                (Fin.removeNth p I)))))) w := by
                  simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
                  rw [show (6 : Fin 8) = Fin.succ (5 : Fin 7) by rfl,
                    Fin.cases_succ]
                  rw [show (5 : Fin 7) = Fin.succ (4 : Fin 6) by rfl,
                    Fin.cases_succ]
                  rw [show (4 : Fin 6) = Fin.succ (3 : Fin 5) by rfl,
                    Fin.cases_succ]
                  rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl,
                    Fin.cases_succ]
                  rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl,
                    Fin.cases_succ]
                  rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl,
                    Fin.cases_succ]
                  rfl
                rw [hpath6] at h6
                exact h6.symm
              · apply (Fin.insertNth_eq_iff).2
                constructor
                · have h7 := congrFun hpath (7 : Fin 8)
                  have hpath7 :
                      targetEightPathIndex I p q r t u v w x 7 =
                        (Fin.removeNth w
                          (Fin.removeNth v
                            (Fin.removeNth u
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q
                                    (Fin.removeNth p I))))))) x := by
                    simp only [targetEightPathIndex, targetEightIndex, targetSevenIndex]
                    rw [show (7 : Fin 8) = Fin.succ (6 : Fin 7) by rfl,
                      Fin.cases_succ]
                    rw [show (6 : Fin 7) = Fin.succ (5 : Fin 6) by rfl,
                      Fin.cases_succ]
                    rw [show (5 : Fin 6) = Fin.succ (4 : Fin 5) by rfl,
                      Fin.cases_succ]
                    rw [show (4 : Fin 5) = Fin.succ (3 : Fin 4) by rfl,
                      Fin.cases_succ]
                    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl,
                      Fin.cases_succ]
                    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl,
                      Fin.cases_succ]
                    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl,
                      Fin.cases_succ]
                  rw [hpath7] at h7
                  exact h7.symm
                · simp [targetEightResidualIndex]

set_option maxHeartbeats 18000000 in
lemma targetEightPathAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 8 → Fin n) :
    targetEightPathAggregate b pm K =
      ∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
        ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
          ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
            ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
              ∑ R : Fin (2 * s + 2) → Fin n,
                b (targetEightInsertedPath p q r t u v w x K R) *
                  (normalEvenHermiteCoeff (s + 1) *
                    evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold targetEightPathAggregate
  have hsum (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
      (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
      (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
      (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
      (F : (Fin (2 * s + 10) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 10) → Fin n,
        F I * (if targetEightPathIndex I p q r t u v w x = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (targetEightInsertedPath p q r t u v w x K R) := by
    let tset : Finset (Fin (2 * s + 10) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 10) → Fin n)).filter
        (fun I => targetEightPathIndex I p q r t u v w x = K)
    have hfilter :
        (∑ I ∈ tset, F I) =
          ∑ I : Fin (2 * s + 10) → Fin n,
            F I * (if targetEightPathIndex I p q r t u v w x = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : targetEightPathIndex I p q r t u v w x = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (targetEightInsertedPath p q r t u v w x K R)) = ∑ I ∈ tset, F I := by
      refine Finset.sum_bij
        (fun R _ => targetEightInsertedPath p q r t u v w x K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [tset, targetEightInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have hres := congrArg
          (fun I => targetEightResidualIndex I p q r t u v w x) h
        simpa [targetEightInsertedPath_residual] using hres
      · intro I hI
        refine ⟨targetEightResidualIndex I p q r t u v w x, Finset.mem_univ _, ?_⟩
        exact targetEightInsertedPath_reconstruct I p q r t u v w x K
          (Finset.mem_filter.1 hI).2
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
        ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
          ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
            ∑ v : Fin (2 * s + 5), ∑ w : Fin (2 * s + 4),
              ∑ x : Fin (2 * s + 3),
                b I * normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1) pm
                    (targetEightResidualIndex I p q r t u v w x) *
                  (if targetEightPathIndex I p q r t u v w x = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
        ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
          ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
            ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
              ∑ I : Fin (2 * s + 10) → Fin n,
                b I * normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1) pm
                    (targetEightResidualIndex I p q r t u v w x) *
                  (if targetEightPathIndex I p q r t u v w x = K then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
        ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
          ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
            ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
              ∑ R : Fin (2 * s + 2) → Fin n,
                b (targetEightInsertedPath p q r t u v w x K R) *
                  (normalEvenHermiteCoeff (s + 1) *
                    evenPairProductOfProjTwo (s := s + 1) pm R) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw
      apply Finset.sum_congr rfl
      intro x hx
      rw [hsum p q r t u v w x (fun I =>
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (targetEightResidualIndex I p q r t u v w x))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [targetEightInsertedPath_residual]
      ring

/-- The embedding of the `2s + 2` residual slots as the last `2s + 2` slots of `Fin (2s + 10)`. -/
def targetEightTailSlotGeneral {s : ℕ} :
    Fin (2 * s + 2) → Fin (2 * s + 10) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 8 j)

/-- For insertion positions `p, …, x`, the map `Fin (2s + 10) → Fin (2s + 10)` sending the position
at which the `j`-th target entry is inserted to `j < 8`, and the remaining positions, in order, to
the tail slots `8, 9, …`. -/
def targetEightTransportSlotGeneral {s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3)) :
    Fin (2 * s + 10) → Fin (2 * s + 10) :=
  @Fin.insertNth (2 * s + 9)
      (fun _ : Fin (2 * s + 10) => Fin (2 * s + 10)) p
      (0 : Fin (2 * s + 10))
    (@Fin.insertNth (2 * s + 8)
      (fun _ : Fin (2 * s + 9) => Fin (2 * s + 10)) q
      (1 : Fin (2 * s + 10))
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 10)) r
        (2 : Fin (2 * s + 10))
        (@Fin.insertNth (2 * s + 6)
          (fun _ : Fin (2 * s + 7) => Fin (2 * s + 10)) t
          (3 : Fin (2 * s + 10))
          (@Fin.insertNth (2 * s + 5)
            (fun _ : Fin (2 * s + 6) => Fin (2 * s + 10)) u
            (4 : Fin (2 * s + 10))
            (@Fin.insertNth (2 * s + 4)
              (fun _ : Fin (2 * s + 5) => Fin (2 * s + 10)) v
              (5 : Fin (2 * s + 10))
              (@Fin.insertNth (2 * s + 3)
                (fun _ : Fin (2 * s + 4) => Fin (2 * s + 10)) w
                (6 : Fin (2 * s + 10))
                (@Fin.insertNth (2 * s + 2)
                  (fun _ : Fin (2 * s + 3) => Fin (2 * s + 10)) x
                  (7 : Fin (2 * s + 10))
                  (targetEightTailSlotGeneral (s := s)))))))))

/-- The canonical inserted tuple: `K` in the first eight slots, followed by the residual
tuple `R`. -/
def targetEightCanonicalPath {n s : ℕ} (K : Fin 8 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 10) → Fin n :=
  (0 : Fin (2 * s + 10)).insertNth (K 0)
    ((0 : Fin (2 * s + 9)).insertNth (K 1)
      ((0 : Fin (2 * s + 8)).insertNth (K 2)
        ((0 : Fin (2 * s + 7)).insertNth (K 3)
          ((0 : Fin (2 * s + 6)).insertNth (K 4)
            ((0 : Fin (2 * s + 5)).insertNth (K 5)
              ((0 : Fin (2 * s + 4)).insertNth (K 6)
                ((0 : Fin (2 * s + 3)).insertNth (K 7) R)))))))

lemma targetEightTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3)) :
    Function.Injective (targetEightTransportSlotGeneral p q r t u v w x) := by
  have htail : Function.Injective (targetEightTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [targetEightTailSlotGeneral] using hv
  have htail_gt (j : Fin (2 * s + 2)) :
      7 < (targetEightTailSlotGeneral (s := s) j).val := by
    simp [targetEightTailSlotGeneral, Fin.natAdd]
    omega
  have hval7 : ((7 : Fin (2 * s + 10)).val) = 7 := by
    change 7 % (2 * s + 10) = 7
    exact Nat.mod_eq_of_lt (by omega)
  have hval6 : ((6 : Fin (2 * s + 10)).val) = 6 := by
    change 6 % (2 * s + 10) = 6
    exact Nat.mod_eq_of_lt (by omega)
  have hval5 : ((5 : Fin (2 * s + 10)).val) = 5 := by
    change 5 % (2 * s + 10) = 5
    exact Nat.mod_eq_of_lt (by omega)
  have hval4 : ((4 : Fin (2 * s + 10)).val) = 4 := by
    change 4 % (2 * s + 10) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hval3 : ((3 : Fin (2 * s + 10)).val) = 3 := by
    change 3 % (2 * s + 10) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hval2 : ((2 : Fin (2 * s + 10)).val) = 2 := by
    change 2 % (2 * s + 10) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hval1 : ((1 : Fin (2 * s + 10)).val) = 1 := by
    change 1 % (2 * s + 10) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval0 : ((0 : Fin (2 * s + 10)).val) = 0 := by
    change 0 % (2 * s + 10) = 0
    simp
  have htail_ne (y : Fin (2 * s + 10)) (hy : y.val < 8)
      (j : Fin (2 * s + 2)) :
      targetEightTailSlotGeneral (s := s) j ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    omega
  have insert_ne {a : ℕ} (p0 : Fin (a + 1))
      (x0 y0 : Fin (2 * s + 10))
      (g : Fin a → Fin (2 * s + 10))
      (hxy : x0 ≠ y0) (hg : ∀ i, g i ≠ y0) (j : Fin (a + 1)) :
      @Fin.insertNth a (fun _ : Fin (a + 1) => Fin (2 * s + 10)) p0 x0 g j ≠ y0 := by
    exact insertNth_ne_of_ne_of_ne p0 x0 y0 g hxy hg j
  let S7 : Fin (2 * s + 3) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 2)
      (fun _ : Fin (2 * s + 3) => Fin (2 * s + 10)) x
      (7 : Fin (2 * s + 10)) (targetEightTailSlotGeneral (s := s))
  have hS7 : Function.Injective
      (@Fin.insertNth (2 * s + 2)
        (fun _ : Fin (2 * s + 3) => Fin (2 * s + 10)) x
        (7 : Fin (2 * s + 10)) (targetEightTailSlotGeneral (s := s))) := by
    exact insertNth_injective_of_injective x 7
      (targetEightTailSlotGeneral (s := s)) htail
      (fun j => htail_ne (7 : Fin (2 * s + 10)) (by
        rw [hval7]
        omega) j)
  have hS7_ne (y : Fin (2 * s + 10)) (hy : y.val < 7)
      (j : Fin (2 * s + 3)) :
      (@Fin.insertNth (2 * s + 2)
        (fun _ : Fin (2 * s + 3) => Fin (2 * s + 10)) x
        (7 : Fin (2 * s + 10)) (targetEightTailSlotGeneral (s := s))) j ≠ y := by
    apply insert_ne x (7 : Fin (2 * s + 10)) y
      (targetEightTailSlotGeneral (s := s))
    · intro h
      have hv := congrArg Fin.val h
      rw [hval7] at hv
      omega
    · exact fun i => htail_ne y (by omega) i
  let S6 : Fin (2 * s + 4) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 3)
      (fun _ : Fin (2 * s + 4) => Fin (2 * s + 10)) w
      (6 : Fin (2 * s + 10)) S7
  have hS6 : Function.Injective
      (@Fin.insertNth (2 * s + 3)
        (fun _ : Fin (2 * s + 4) => Fin (2 * s + 10)) w
        (6 : Fin (2 * s + 10)) S7) := by
    exact insertNth_injective_of_injective w 6 S7 hS7
      (fun j => hS7_ne (6 : Fin (2 * s + 10)) (by
        rw [hval6]
        omega) j)
  have hS6_ne (y : Fin (2 * s + 10)) (hy : y.val < 6)
      (j : Fin (2 * s + 4)) :
      (@Fin.insertNth (2 * s + 3)
        (fun _ : Fin (2 * s + 4) => Fin (2 * s + 10)) w
        (6 : Fin (2 * s + 10)) S7) j ≠ y := by
    apply insert_ne w (6 : Fin (2 * s + 10)) y S7
    · intro h
      have hv := congrArg Fin.val h
      rw [hval6] at hv
      omega
    · exact fun i => hS7_ne y (by omega) i
  let S5 : Fin (2 * s + 5) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 10)) v
      (5 : Fin (2 * s + 10)) S6
  have hS5 : Function.Injective
      (@Fin.insertNth (2 * s + 4)
        (fun _ : Fin (2 * s + 5) => Fin (2 * s + 10)) v
        (5 : Fin (2 * s + 10)) S6) := by
    exact insertNth_injective_of_injective v 5 S6 hS6
      (fun j => hS6_ne (5 : Fin (2 * s + 10)) (by
        rw [hval5]
        omega) j)
  have hS5_ne (y : Fin (2 * s + 10)) (hy : y.val < 5)
      (j : Fin (2 * s + 5)) :
      (@Fin.insertNth (2 * s + 4)
        (fun _ : Fin (2 * s + 5) => Fin (2 * s + 10)) v
        (5 : Fin (2 * s + 10)) S6) j ≠ y := by
    apply insert_ne v (5 : Fin (2 * s + 10)) y S6
    · intro h
      have hv := congrArg Fin.val h
      rw [hval5] at hv
      omega
    · exact fun i => hS6_ne y (by omega) i
  let S4 : Fin (2 * s + 6) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 10)) u
      (4 : Fin (2 * s + 10)) S5
  have hS4 : Function.Injective
      (@Fin.insertNth (2 * s + 5)
        (fun _ : Fin (2 * s + 6) => Fin (2 * s + 10)) u
        (4 : Fin (2 * s + 10)) S5) := by
    exact insertNth_injective_of_injective u 4 S5 hS5
      (fun j => hS5_ne (4 : Fin (2 * s + 10)) (by
        rw [hval4]
        omega) j)
  have hS4_ne (y : Fin (2 * s + 10)) (hy : y.val < 4)
      (j : Fin (2 * s + 6)) :
      (@Fin.insertNth (2 * s + 5)
        (fun _ : Fin (2 * s + 6) => Fin (2 * s + 10)) u
        (4 : Fin (2 * s + 10)) S5) j ≠ y := by
    apply insert_ne u (4 : Fin (2 * s + 10)) y S5
    · intro h
      have hv := congrArg Fin.val h
      rw [hval4] at hv
      omega
    · exact fun i => hS5_ne y (by omega) i
  let S3 : Fin (2 * s + 7) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 6)
      (fun _ : Fin (2 * s + 7) => Fin (2 * s + 10)) t
      (3 : Fin (2 * s + 10)) S4
  have hS3 : Function.Injective
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 10)) t
        (3 : Fin (2 * s + 10)) S4) := by
    exact insertNth_injective_of_injective t 3 S4 hS4
      (fun j => hS4_ne (3 : Fin (2 * s + 10)) (by
        rw [hval3]
        omega) j)
  have hS3_ne (y : Fin (2 * s + 10)) (hy : y.val < 3)
      (j : Fin (2 * s + 7)) :
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 10)) t
        (3 : Fin (2 * s + 10)) S4) j ≠ y := by
    apply insert_ne t (3 : Fin (2 * s + 10)) y S4
    · intro h
      have hv := congrArg Fin.val h
      rw [hval3] at hv
      omega
    · exact fun i => hS4_ne y (by omega) i
  let S2 : Fin (2 * s + 8) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 7)
      (fun _ : Fin (2 * s + 8) => Fin (2 * s + 10)) r
      (2 : Fin (2 * s + 10)) S3
  have hS2 : Function.Injective
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 10)) r
        (2 : Fin (2 * s + 10)) S3) := by
    exact insertNth_injective_of_injective r 2 S3 hS3
      (fun j => hS3_ne (2 : Fin (2 * s + 10)) (by
        rw [hval2]
        omega) j)
  have hS2_ne (y : Fin (2 * s + 10)) (hy : y.val < 2)
      (j : Fin (2 * s + 8)) :
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 10)) r
        (2 : Fin (2 * s + 10)) S3) j ≠ y := by
    apply insert_ne r (2 : Fin (2 * s + 10)) y S3
    · intro h
      have hv := congrArg Fin.val h
      rw [hval2] at hv
      omega
    · exact fun i => hS3_ne y (by omega) i
  let S1 : Fin (2 * s + 9) → Fin (2 * s + 10) :=
    @Fin.insertNth (2 * s + 8)
      (fun _ : Fin (2 * s + 9) => Fin (2 * s + 10)) q
      (1 : Fin (2 * s + 10)) S2
  have hS1 : Function.Injective
      (@Fin.insertNth (2 * s + 8)
        (fun _ : Fin (2 * s + 9) => Fin (2 * s + 10)) q
        (1 : Fin (2 * s + 10)) S2) := by
    exact insertNth_injective_of_injective q 1 S2 hS2
      (fun j => hS2_ne (1 : Fin (2 * s + 10)) (by
        rw [hval1]
        omega) j)
  have hS1_ne (y : Fin (2 * s + 10)) (hy : y.val < 1)
      (j : Fin (2 * s + 9)) :
      (@Fin.insertNth (2 * s + 8)
        (fun _ : Fin (2 * s + 9) => Fin (2 * s + 10)) q
        (1 : Fin (2 * s + 10)) S2) j ≠ y := by
    apply insert_ne q (1 : Fin (2 * s + 10)) y S2
    · intro h
      have hv := congrArg Fin.val h
      rw [hval1] at hv
      omega
    · exact fun i => hS2_ne y (by omega) i
  have hS0 : Function.Injective
      (@Fin.insertNth (2 * s + 9)
        (fun _ : Fin (2 * s + 10) => Fin (2 * s + 10)) p
        (0 : Fin (2 * s + 10)) S1) :=
    insertNth_injective_of_injective p 0 S1 hS1
      (fun j => hS1_ne (0 : Fin (2 * s + 10)) (by
        rw [hval0]
        omega) j)
  simpa [targetEightTransportSlotGeneral, S1, S2, S3, S4, S5, S6, S7] using hS0

lemma targetEightInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    targetEightInsertedPath p q r t u v w x K R =
      targetEightCanonicalPath K R ∘
        targetEightTransportSlotGeneral p q r t u v w x := by
  let S : Fin (2 * s + 10) → Fin n := targetEightCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, targetEightCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, targetEightCanonicalPath]
  have h2 : S 2 = K 2 := by simp [S, targetEightCanonicalPath]; rfl
  have h3 : S 3 = K 3 := by simp [S, targetEightCanonicalPath]; rfl
  have h4 : S 4 = K 4 := by simp [S, targetEightCanonicalPath]; rfl
  have h5 : S 5 = K 5 := by simp [S, targetEightCanonicalPath]; rfl
  have h6 : S 6 = K 6 := by simp [S, targetEightCanonicalPath]; rfl
  have h7 : S 7 = K 7 := by simp [S, targetEightCanonicalPath]; rfl
  have htail_index (j : Fin (2 * s + 2)) :
      targetEightTailSlotGeneral (s := s) j =
        j.succ.succ.succ.succ.succ.succ.succ.succ := by
    apply Fin.ext
    simp [targetEightTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ targetEightTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, targetEightCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
      (u.insertNth 4 (v.insertNth 5
        (w.insertNth 6 (x.insertNth 7
          (targetEightTailSlotGeneral (s := s)))))))))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (r.insertNth 2 (t.insertNth 3 (u.insertNth 4
      (v.insertNth 5 (w.insertNth 6
        (x.insertNth 7 (targetEightTailSlotGeneral (s := s))))))))
  have hcomp3 := evenTwo_comp_insertNth S r 2
    (t.insertNth 3 (u.insertNth 4 (v.insertNth 5
      (w.insertNth 6 (x.insertNth 7
        (targetEightTailSlotGeneral (s := s)))))))
  have hcomp4 := evenTwo_comp_insertNth S t 3
    (u.insertNth 4 (v.insertNth 5 (w.insertNth 6
      (x.insertNth 7 (targetEightTailSlotGeneral (s := s))))))
  have hcomp5 := evenTwo_comp_insertNth S u 4
    (v.insertNth 5 (w.insertNth 6
      (x.insertNth 7 (targetEightTailSlotGeneral (s := s)))))
  have hcomp6 := evenTwo_comp_insertNth S v 5
    (w.insertNth 6 (x.insertNth 7 (targetEightTailSlotGeneral (s := s))))
  have hcomp7 := evenTwo_comp_insertNth S w 6
    (x.insertNth 7 (targetEightTailSlotGeneral (s := s)))
  have hcomp8 := evenTwo_comp_insertNth S x 7
    (targetEightTailSlotGeneral (s := s))
  calc
    targetEightInsertedPath p q r t u v w x K R =
        p.insertNth (S 0)
          (q.insertNth (S 1)
            (r.insertNth (S 2)
              (t.insertNth (S 3)
                (u.insertNth (S 4)
                  (v.insertNth (S 5)
                    (w.insertNth (S 6)
                      (x.insertNth (S 7)
                        (S ∘ targetEightTailSlotGeneral (s := s))))))))) := by
      simp [targetEightInsertedPath, h0, h1, h2, h3, h4, h5, h6, h7, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
          (u.insertNth 4 (v.insertNth 5
            (w.insertNth 6 (x.insertNth 7
              (targetEightTailSlotGeneral (s := s))))))))) := by
      rw [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5, hcomp6, hcomp7, hcomp8]
    _ = targetEightCanonicalPath K R ∘
        targetEightTransportSlotGeneral p q r t u v w x := by rfl

lemma barycenter_targetEightInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
    (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
    (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
    (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3))
    (K : Fin 8 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 10) f
        (targetEightInsertedPath p q r t u v w x K R) =
      barycenter (2 * s + 10) f (targetEightCanonicalPath K R) := by
  rw [targetEightInsertedPath_eq_canonical_comp]
  simpa [targetEightTransportSlotGeneral,
    targetEightTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (targetEightTransportSlotGeneral p q r t u v w x)
        (Finite.injective_iff_bijective.1
          (targetEightTransportSlotGeneral_injective p q r t u v w x)))
      f (targetEightCanonicalPath K R))

lemma targetEightPathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 8 → Fin n) :
    targetEightPathAggregate (barycenter (2 * s + 10) f) pm K =
      ((2 * s + 10) * (2 * s + 9) * (2 * s + 8) * (2 * s + 7) *
          (2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 10) f (targetEightCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [targetEightPathAggregate_eq_inserted]
  simp_rw [barycenter_targetEightInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 10) f (targetEightCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
      ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
        ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
          ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
            ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 10) * (2 * s + 9) * (2 * s + 8) * (2 * s + 7) *
        (2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
      ∑ R, F R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The index tuple `(K, i, j, U)` of length `2t + 10`. -/
def targetEightSpherePath {n t : ℕ} (K : Fin 8 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 10) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2) (Fin.cons (K 3)
    (Fin.cons (K 4) (Fin.cons (K 5) (Fin.cons (K 6) (Fin.cons (K 7)
      (Fin.cons i (Fin.cons j U)))))))))

/-- The `n × n` slice `(i, j) ↦ barycenter f (K, i, j, U)` of the degree-`(2t+10)` barycenter. -/
def targetEightSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 10) f (targetEightSpherePath K i j U)

/-- The symmetrization of `targetEightSphereSliceMatrix`. -/
def targetEightSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (targetEightSphereSliceMatrix f K U i j +
      targetEightSphereSliceMatrix f K U j i) / 2

lemma targetEightSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 8 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (targetEightSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [targetEightSphereSymSliceMatrix]
  ring

lemma targetEightSpherePath_eq_canonical {n t : ℕ} (K : Fin 8 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    targetEightCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      targetEightSpherePath K i j U := by
  simp [targetEightCanonicalPath, targetEightSpherePath, Fin.insertNth_zero']

lemma targetEightSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 8 → Fin n) :
    targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
        (projPerpMatrix θ) K =
      ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
          (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := targetEightPathAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  rw [hcollapse]
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 10) f (targetEightCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
      (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
  have hsplit1 :
      (∑ R : Fin (2 * t + 2) → Fin n, G R) =
        ∑ i : Fin n, ∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R) := by
    simpa using (sum_cons_index (k := 2 * t + 1) (n := n) G)
  have hsplit2 (i : Fin n) :
      (∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R)) =
        ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
    simpa using (sum_cons_index (k := 2 * t) (n := n)
      (fun R : Fin (2 * t + 1) → Fin n => G (Fin.cons i R)))
  rw [hsplit1]
  simp_rw [hsplit2]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
        G (Fin.cons i (Fin.cons j U))) =
      normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      targetEightSphereSliceMatrix f K U i j * θ i * θ j
    have hfactor :
        (∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (c * w U) * H U i j) =
          c * ∑ U : Fin (2 * t) → Fin n, w U *
            (∑ i : Fin n, ∑ j : Fin n, H U i j) := by
      calc
        (∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (c * w U) * H U i j) =
            ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n,
              (c * w U) * ∑ j : Fin n, H U i j := by
          apply Finset.sum_congr rfl
          intro U hU
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = ∑ U : Fin (2 * t) → Fin n, c *
              (w U * ∑ i : Fin n, ∑ j : Fin n, H U i j) := by
          apply Finset.sum_congr rfl
          intro U hU
          calc
            (∑ i : Fin n, (c * w U) * ∑ j : Fin n, H U i j) =
                ∑ i : Fin n, c * (w U * ∑ j : Fin n, H U i j) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = c * ∑ i : Fin n, w U * ∑ j : Fin n, H U i j := by
              rw [Finset.mul_sum]
            _ = c * (w U * ∑ i : Fin n, ∑ j : Fin n, H U i j) := by
              congr 1
              rw [← Finset.mul_sum]
        _ = c * ∑ U : Fin (2 * t) → Fin n, w U *
              (∑ i : Fin n, ∑ j : Fin n, H U i j) := by
          rw [Finset.mul_sum]
    have hterm (U : Fin (2 * t) → Fin n) (i j : Fin n) :
        G (Fin.cons i (Fin.cons j U)) = (c * w U) * H U i j := by
      dsimp [G, c, w, H]
      rw [targetEightSpherePath_eq_canonical]
      have hprod :
          evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ)
              (Fin.cons i (Fin.cons j U) : Fin (2 * (t + 1)) → Fin n) =
            θ i * θ j * ∏ q : Fin (2 * t), θ (U q) := by
        rw [← prod_eq_evenPairProductOfProjTwo_projPerpMatrix θ
          (s := t + 1)
          (Fin.cons i (Fin.cons j U) : Fin (2 * (t + 1)) → Fin n)]
        simp only [Nat.mul_succ]
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp
        ring
      rw [hprod]
      simp [targetEightSphereSliceMatrix]
      ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U))) =
        ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
        exact evenFourSphere_sum_comm₃
          (fun i j U => G (Fin.cons i (Fin.cons j U)))
      _ = ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (c * w U) * H U i j := by
        apply Finset.sum_congr rfl
        intro U hU
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm U i j
      _ = c * ∑ U : Fin (2 * t) → Fin n, w U *
            (∑ i : Fin n, ∑ j : Fin n, H U i j) := hfactor
      _ = _ := by rfl
  calc
    ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
        (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
        (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              targetEightSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = _ := by ring

lemma targetEightSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 8 → Fin n) :
    (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
          (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [targetEightSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenFourSphere_sum_quadratic_sym]
    simp [targetEightSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        targetEightSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenFourSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

set_option maxHeartbeats 5000000 in
lemma targetEightSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (targetEightSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 10) f := by
  classical
  have hcons {k : ℕ} (G : (Fin (k + 1) → Fin n) → ℝ) :
      (∑ I : Fin (k + 1) → Fin n, G I) =
        ∑ a : Fin n, ∑ J : Fin k → Fin n, G (Fin.cons a J) := by
    simpa using (sum_cons_index (k := k) (n := n) G)
  let F : (Fin 8 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (targetEightSphereSliceMatrix f K U i j) ^ 2
  have hK :
      (∑ K : Fin 8 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n, ∑ k7 : Fin n,
            ∑ K0 : Fin 0 → Fin n,
              F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons k7 K0)))))))) := by
    rw [hcons]
    simp_rw [hcons]
  have hnormal :
      hsNormSqBarycenter (2 * t + 10) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n, ∑ k7 : Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                (barycenter (2 * t + 10) f
                  (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                    (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                      (Fin.cons k7 (Fin.cons i (Fin.cons j U))))))))))) ^ 2 := by
    let B : (Fin (2 * t + 10) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 10) f I) ^ 2
    unfold hsNormSqBarycenter
    rw [hcons]
    simp_rw [hcons]
  change (∑ K : Fin 8 → Fin n, F K) = _
  rw [hK]
  simp only [F]
  simp
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n, ∑ k7 : Fin n,
          ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (barycenter (2 * t + 10) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons k7 (Fin.cons i (Fin.cons j U))))))))))) ^ 2) =
      ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n, ∑ k7 : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 10) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons k7 (Fin.cons i (Fin.cons j U))))))))))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k0 hk0
    apply Finset.sum_congr rfl
    intro k1 hk1
    apply Finset.sum_congr rfl
    intro k2 hk2
    apply Finset.sum_congr rfl
    intro k3 hk3
    apply Finset.sum_congr rfl
    intro k4 hk4
    apply Finset.sum_congr rfl
    intro k5 hk5
    apply Finset.sum_congr rfl
    intro k6 hk6
    apply Finset.sum_congr rfl
    intro k7 hk7
    exact (evenFourSphere_sum_comm₃
      (fun i j U =>
        (barycenter (2 * t + 10) f
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
            (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
              (Fin.cons k7 (Fin.cons i (Fin.cons j U))))))))))) ^ 2)).symm
  exact horder.trans hnormal.symm

lemma targetEightSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (targetEightSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 10) f := by
  classical
  rw [← targetEightSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (targetEightSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((targetEightSphereSliceMatrix f K U i j) ^ 2 +
          (targetEightSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [targetEightSphereSymSliceMatrix]
    nlinarith [sq_nonneg (targetEightSphereSliceMatrix f K U i j -
      targetEightSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((targetEightSphereSliceMatrix f K U i j) ^ 2 +
          (targetEightSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (targetEightSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (targetEightSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (targetEightSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((targetEightSphereSliceMatrix f K U i j) ^ 2 +
            (targetEightSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (targetEightSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (targetEightSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((targetEightSphereSliceMatrix f K U i j) ^ 2 +
            (targetEightSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (targetEightSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

lemma targetEightSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 8 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 8) *
        barycenter (2 * t + 8) f
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4))
              (K 5)) (K 6)) (K 7)) := by
  have hdiag : ∀ i : Fin n,
      targetEightSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 10) f (targetEightSpherePath K i i U) := by
    intro i
    dsimp [targetEightSphereSymSliceMatrix, targetEightSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 9) → Fin n) :
      barycenter (2 * t + 10) f (Fin.cons a R) =
        barycenter (2 * t + 10) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 9) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 10) f (targetEightSpherePath K i i U) =
        barycenter (2 * t + 10) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4))
                (K 5)) (K 6)) (K 7)))) := by
    dsimp [targetEightSpherePath]
    rw [hmove (K 0)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 1)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 2)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 3)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 4)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 5)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 6)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 7)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
  simp_rw [hdiag, hrot]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 8) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4))
          (K 5)) (K 6)) (K 7))
  rw [htrace]
  push_cast
  ring

set_option maxHeartbeats 5000000 in
lemma targetEightSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f := by
  classical
  have hsnoc {k : ℕ} (G : (Fin (k + 1) → Fin n) → ℝ) :
      (∑ I : Fin (k + 1) → Fin n, G I) =
        ∑ a : Fin n, ∑ J : Fin k → Fin n, G (Fin.snoc J a) := by
    simpa using (sum_snoc_index (K := k) (n := n) G)
  have hmass :
      hsNormSqBarycenter (2 * t + 8) f =
        ∑ k7 : Fin n, ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n,
          ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              (barycenter (2 * t + 8) f
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                  (Fin.snoc (Fin.snoc U k0) k1) k2) k3) k4) k5) k6) k7)) ^ 2 := by
    let B : (Fin (2 * t + 8) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 8) f I) ^ 2
    unfold hsNormSqBarycenter
    rw [hsnoc]
    simp_rw [hsnoc]
  simp_rw [targetEightSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq]
  let c : ℝ := 2 * (t : ℝ) + 8
  let G : (Fin 8 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n,
      (c * barycenter (2 * t + 8) f
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4))
            (K 5)) (K 6)) (K 7))) ^ 2
  have hKraw :
      (∑ K : Fin 8 → Fin n, G K) =
        ∑ k7 : Fin n, ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n,
          ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ K0 : Fin 0 → Fin n,
              G (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc (Fin.snoc K0 k0) k1) k2) k3) k4) k5) k6) k7) := by
    rw [hsnoc]
    simp_rw [hsnoc]
  have hsnoc_cons (k0 k1 k2 k3 k4 k5 k6 k7 : Fin n)
      (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc K0 k0) k1) k2) k3) k4) k5) k6) k7 :
          Fin 8 → Fin n) =
        Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
          (Fin.cons k4 (Fin.cons k5 (Fin.cons k6 (Fin.cons k7 K0))))))) := by
    funext j
    fin_cases j <;> rfl
  have hK :
      (∑ K : Fin 8 → Fin n, G K) =
        ∑ k7 : Fin n, ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n,
          ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ K0 : Fin 0 → Fin n,
              G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons k7 K0)))))))) := by
    calc
      (∑ K : Fin 8 → Fin n, G K) =
          ∑ k7 : Fin n, ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n,
            ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
              ∑ K0 : Fin 0 → Fin n,
                G (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                  (Fin.snoc (Fin.snoc K0 k0) k1) k2) k3) k4) k5) k6) k7) := hKraw
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k7 hk7
        apply Finset.sum_congr rfl
        intro k6 hk6
        apply Finset.sum_congr rfl
        intro k5 hk5
        apply Finset.sum_congr rfl
        intro k4 hk4
        apply Finset.sum_congr rfl
        intro k3 hk3
        apply Finset.sum_congr rfl
        intro k2 hk2
        apply Finset.sum_congr rfl
        intro k1 hk1
        apply Finset.sum_congr rfl
        intro k0 hk0
        apply Finset.sum_congr rfl
        intro K0 hK0
        rw [hsnoc_cons k0 k1 k2 k3 k4 k5 k6 k7 K0]
  have hcoord0 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 0 = x0 := by rfl
  have hcoord1 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 1 = x1 := by rfl
  have hcoord2 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 2 = x2 := by rfl
  have hcoord3 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 3 = x3 := by rfl
  have hcoord4 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 4 = x4 := by rfl
  have hcoord5 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 5 = x5 := by rfl
  have hcoord6 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 6 = x6 := by rfl
  have hcoord7 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 (Fin.cons x6 (Fin.cons x7 K0))))))) :
          Fin 8 → Fin n) 7 = x7 := by rfl
  change (∑ K : Fin 8 → Fin n, G K) =
    (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f
  rw [hK]
  simp only [G, hcoord0, hcoord1, hcoord2, hcoord3, hcoord4, hcoord5,
    hcoord6, hcoord7, Fintype.sum_unique, mul_pow]
  calc
    _ = c ^ 2 *
        (∑ k7 : Fin n, ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n,
          ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              (barycenter (2 * t + 8) f
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                  (Fin.snoc (Fin.snoc U k0) k1) k2) k3) k4) k5) k6) k7)) ^ 2) := by
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [hmass]

set_option maxHeartbeats 5000000 in
lemma targetEightSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
              (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 10) f +
            (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ :=
    ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
      (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (targetEightSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using (targetEightSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 8 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          targetEightPathAggregate (s := t)
            (barycenter (2 * t + 10) f) pm K) := by
      unfold targetEightPathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r0 hr0
      apply Finset.measurable_sum
      intro t0 ht0
      apply Finset.measurable_sum
      intro u0 hu0
      apply Finset.measurable_sum
      intro v0 hv0
      apply Finset.measurable_sum
      intro w0 hw0
      apply Finset.measurable_sum
      intro x0 hx0
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if targetEightPathIndex I p q r0 t0 u0 v0 w0 x0 = K then
            (1 : ℝ) else 0) := measurable_const
      exact (((((measurable_const.mul measurable_const).mul
        (heven (targetEightResidualIndex I p q r0 t0 u0 v0 w0 x0))).mul
          hind)))
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (targetEightSphereSymSliceMatrix f K U)
      (targetEightSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [g]
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun K _ => by
        apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
        intro U hU
        exact hquad K U)]
    apply Finset.sum_congr rfl
    intro K hK
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun U _ => hquad K U)]
    apply Finset.sum_congr rfl
    intro U hU
    exact hquad_eq K U
  have hfactor (H : (Fin 8 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 8 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 8 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (targetEightSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 8 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (targetEightSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 10) f +
          (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f := by
    rw [hfactor2, targetEightSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (targetEightSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (targetEightSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, targetEightSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 10) f +
            (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
              (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 10) f +
            (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)) := by
      dsimp [a, c]
      ring

/-- The target-eight contraction at a frame `A` and target `J`: as `targetEightNormalContraction`,
with the residual factor `normalEvenHermiteCoeff (s + 1)` times the pair product of `pm` on the
residual tuple. It equals `applyRectTensor A (targetEightPathAggregate b pm) J`
(`targetEightTargetContraction_applyRectTensor`). -/
def targetEightTargetContraction {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (J : Fin 8 → Fin m) : ℝ :=
  ∑ I : Fin (2 * s + 10) → Fin n, b I *
    (∑ p : Fin (2 * s + 10), A (J 0) (I p) *
      (∑ q : Fin (2 * s + 9), A (J 1) ((Fin.removeNth p I) q) *
        (∑ r : Fin (2 * s + 8), A (J 2)
          ((Fin.removeNth q (Fin.removeNth p I)) r) *
          (∑ t : Fin (2 * s + 7), A (J 3)
            ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
            (∑ u : Fin (2 * s + 6), A (J 4)
              ((Fin.removeNth t
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
              (∑ v : Fin (2 * s + 5), A (J 5)
                ((Fin.removeNth u
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                (∑ w : Fin (2 * s + 4), A (J 6)
                  ((Fin.removeNth v
                    (Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I)))))) w) *
                  (∑ x : Fin (2 * s + 3), A (J 7)
                    ((Fin.removeNth w
                      (Fin.removeNth v
                        (Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q
                                (Fin.removeNth p I))))))) x) *
                    (normalEvenHermiteCoeff (s + 1) *
                      evenPairProductOfProjTwo (s := s + 1) pm
                        (targetEightResidualIndex I p q r t u v w x))))))))))

set_option maxHeartbeats 16000000 in
lemma targetEightTargetContraction_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (J : Fin 8 → Fin m) :
    targetEightTargetContraction A b pm J =
      applyRectTensor A (targetEightPathAggregate b pm) J := by
  classical
  unfold applyRectTensor targetEightTargetContraction targetEightPathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 8 → Fin n) → (Fin (2 * s + 10) → Fin n) →
      Fin (2 * s + 10) → Fin (2 * s + 9) → Fin (2 * s + 8) →
        Fin (2 * s + 7) → Fin (2 * s + 6) → Fin (2 * s + 5) →
          Fin (2 * s + 4) → Fin (2 * s + 3) → ℝ :=
    fun K I p q r t u v w x =>
      (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (targetEightResidualIndex I p q r t u v w x) *
        (if targetEightPathIndex I p q r t u v w x = K then 1 else 0)) *
        ∏ j : Fin 8, A (J j) (K j)
  change _ = ∑ K : Fin 8 → Fin n, ∑ I, ∑ p, ∑ q, ∑ r, ∑ t, ∑ u, ∑ v, ∑ w, ∑ x,
    G K I p q r t u v w x
  have hswap :
      (∑ K : Fin 8 → Fin n, ∑ I : Fin (2 * s + 10) → Fin n,
        ∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
          ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
            ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
              ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                G K I p q r t u v w x) =
        ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
              ∑ v : Fin (2 * s + 5), ∑ w : Fin (2 * s + 4),
                ∑ x : Fin (2 * s + 3), ∑ K : Fin 8 → Fin n,
                  G K I p q r t u v w x := by
    calc
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ K : Fin 8 → Fin n,
          ∑ p : Fin (2 * s + 10), ∑ q : Fin (2 * s + 9),
            ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
              ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ K : Fin 8 → Fin n, ∑ q : Fin (2 * s + 9),
            ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
              ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ K : Fin 8 → Fin n,
            ∑ r : Fin (2 * s + 8), ∑ t : Fin (2 * s + 7),
              ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ K : Fin 8 → Fin n, ∑ t : Fin (2 * s + 7),
              ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ K : Fin 8 → Fin n,
              ∑ u : Fin (2 * s + 6), ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
              ∑ K : Fin 8 → Fin n, ∑ v : Fin (2 * s + 5),
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
              ∑ v : Fin (2 * s + 5), ∑ K : Fin 8 → Fin n,
                ∑ w : Fin (2 * s + 4), ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
              ∑ v : Fin (2 * s + 5), ∑ w : Fin (2 * s + 4),
                ∑ K : Fin 8 → Fin n, ∑ x : Fin (2 * s + 3),
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 10) → Fin n, ∑ p : Fin (2 * s + 10),
          ∑ q : Fin (2 * s + 9), ∑ r : Fin (2 * s + 8),
            ∑ t : Fin (2 * s + 7), ∑ u : Fin (2 * s + 6),
              ∑ v : Fin (2 * s + 5), ∑ w : Fin (2 * s + 4),
                ∑ x : Fin (2 * s + 3), ∑ K : Fin 8 → Fin n,
                  G K I p q r t u v w x := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro x hx
  have hpath :
      ∑ K : Fin 8 → Fin n, G K I p q r t u v w x =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (targetEightResidualIndex I p q r t u v w x)) *
          ∏ j : Fin 8, A (J j)
            (targetEightPathIndex I p q r t u v w x j) := by
    dsimp [G]
    rw [Finset.sum_eq_single (targetEightPathIndex I p q r t u v w x)]
    · simp
    · intro K hK hne
      have hne' : targetEightPathIndex I p q r t u v w x ≠ K := by
        intro h
        exact hne h.symm
      simp [hne']
    · simp
  rw [hpath]
  simp only [Fin.prod_univ_succ]
  have h0 : targetEightPathIndex I p q r t u v w x 0 = I p := by rfl
  have h1 : targetEightPathIndex I p q r t u v w x 1 =
      (Fin.removeNth p I) q := by
    rfl
  have h2 : targetEightPathIndex I p q r t u v w x 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    rfl
  have h3 : targetEightPathIndex I p q r t u v w x 3 =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    rfl
  have h4 : targetEightPathIndex I p q r t u v w x 4 =
      (Fin.removeNth t
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    rfl
  have h5 : targetEightPathIndex I p q r t u v w x 5 =
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    rfl
  have h6 : targetEightPathIndex I p q r t u v w x 6 =
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))) w := by
    rfl
  have h7 : targetEightPathIndex I p q r t u v w x 7 =
      (Fin.removeNth w
        (Fin.removeNth v
          (Fin.removeNth u
            (Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I))))))) x := by
    rfl
  have h1' : targetEightPathIndex I p q r t u v w x (Fin.succ (0 : Fin 7)) =
      (Fin.removeNth p I) q := by
    change targetEightPathIndex I p q r t u v w x 1 = _
    exact h1
  have h2' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (0 : Fin 6))) =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    change targetEightPathIndex I p q r t u v w x 2 = _
    exact h2
  have h3' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 5)))) =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    change targetEightPathIndex I p q r t u v w x 3 = _
    exact h3
  have h4' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4))))) =
      (Fin.removeNth t
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    change targetEightPathIndex I p q r t u v w x 4 = _
    exact h4
  have h5' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))))) =
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    change targetEightPathIndex I p q r t u v w x 5 = _
    exact h5
  have h6' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
        (Fin.succ (0 : Fin 2))))))) =
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))) w := by
    change targetEightPathIndex I p q r t u v w x 6 = _
    exact h6
  have h7' : targetEightPathIndex I p q r t u v w x
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
        (Fin.succ (Fin.succ (0 : Fin 1)))))))) =
      (Fin.removeNth w
        (Fin.removeNth v
          (Fin.removeNth u
            (Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I))))))) x := by
    change targetEightPathIndex I p q r t u v w x 7 = _
    exact h7
  have hJ1 : J (Fin.succ (0 : Fin 7)) = J (1 : Fin 8) := by rfl
  have hJ2 : J (Fin.succ (Fin.succ (0 : Fin 6))) = J (2 : Fin 8) := by rfl
  have hJ3 : J (Fin.succ (Fin.succ (Fin.succ (0 : Fin 5)))) = J (3 : Fin 8) := by rfl
  have hJ4 : J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4))))) =
      J (4 : Fin 8) := by rfl
  have hJ5 : J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
      (0 : Fin 3)))))) = J (5 : Fin 8) := by rfl
  have hJ6 : J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
      (Fin.succ (0 : Fin 2))))))) = J (6 : Fin 8) := by rfl
  have hJ7 : J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
      (Fin.succ (Fin.succ (0 : Fin 1)))))))) = J (7 : Fin 8) := by rfl
  rw [h0, h1', h2', h3', h4', h5', h6', h7', hJ1, hJ2, hJ3, hJ4, hJ5,
    hJ6, hJ7]
  ring

/-- The level-eight projection form at a matrix `pm`:
`(8!)⁻¹ ∑_K ((2s+10)!⁻¹ · (applyTensor pm (targetEightPathAggregate b pm))_K)²`. For a
co-isometric frame `A` with unit normal, at `pm = Aᵀ A` and `b` the barycenter, it is the squared
level-eight projection of the restricted truncation. -/
def targetEightProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 8 : ℝ)⁻¹ *
    ∑ K : Fin 8 → Fin n,
      ((Nat.factorial (2 * s + 10) : ℝ)⁻¹ *
        applyTensor pm (targetEightPathAggregate (s := s) b pm) K) ^ 2

lemma targetEightProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    targetEightProjectionForm b (projPerpMatrix θ) ≤
      (Nat.factorial 8 : ℝ)⁻¹ * (Nat.factorial (2 * s + 10) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 8 → Fin n,
          (targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (targetEightPathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 10) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 8 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (targetEightPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 8 → Fin n,
          (c * targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 8 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (targetEightPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 8 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (targetEightPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 8 → Fin n,
          (targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 8 → Fin n,
          (c * targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold targetEightProjectionForm
  calc
    (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ K : Fin 8 → Fin n,
          ((Nat.factorial (2 * s + 10) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (targetEightPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ K : Fin 8 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (targetEightPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ K : Fin 8 → Fin n,
          (c * targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 8 : ℝ)⁻¹ *
        (Nat.factorial (2 * s + 10) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 8 → Fin n,
          (targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (Nat.factorial 8 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 8 → Fin n,
              (targetEightPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 9000000 in
lemma norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 8
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 10) f)))‖ ^ 2 =
      targetEightProjectionForm (barycenter (2 * s + 10) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 10) → Fin n)
      (p : Fin (2 * s + 10)) (q : Fin (2 * s + 9))
      (r : Fin (2 * s + 8)) (t : Fin (2 * s + 7))
      (u : Fin (2 * s + 6)) (v : Fin (2 * s + 5))
      (w : Fin (2 * s + 4)) (x : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          (targetEightResidualIndex I p q r t u v w x j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (targetEightResidualIndex I p q r t u v w x) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (targetEightResidualIndex I p q r t u v w x)
  have hcontract (J : Fin 8 → Fin m) :
      targetEightNormalContraction A (barycenter (2 * s + 10) f) θ
          (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7) =
        applyRectTensor A
          (targetEightPathAggregate (s := s)
            (barycenter (2 * s + 10) f) (A.transpose * A)) J := by
    calc
      targetEightNormalContraction A (barycenter (2 * s + 10) f) θ
          (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7) =
          targetEightTargetContraction A (barycenter (2 * s + 10) f)
            (A.transpose * A) J := by
        unfold targetEightNormalContraction targetEightTargetContraction
        simp_rw [hprod, ← hpm]
      _ = _ := targetEightTargetContraction_applyRectTensor A
        (barycenter (2 * s + 10) f) (A.transpose * A) J
  simp_rw [hcontract] at hgeneric
  unfold targetEightProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_targetEightProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 10) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      targetEightProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 8 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        targetEightPathAggregate (s := s) b pm K) := by
    unfold targetEightPathAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    apply Finset.measurable_sum
    intro r hr
    apply Finset.measurable_sum
    intro t ht
    apply Finset.measurable_sum
    intro u hu
    apply Finset.measurable_sum
    intro v hv
    apply Finset.measurable_sum
    intro w hw
    apply Finset.measurable_sum
    intro x hx
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if targetEightPathIndex I p q r t u v w x = K then (1 : ℝ) else 0) :=
      measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (targetEightResidualIndex I p q r t u v w x))).mul hind
  unfold targetEightProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (targetEightPathAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 8, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- The frame average of the squared level-eight projection of the restricted degree-`(2s+10)`
truncation equals the spherical average of `targetEightProjectionForm` at `projPerpMatrix θ`. -/
theorem lintegral_levelProjL2_eight_even_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 8
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 10) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * s + 10) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (targetEightProjectionForm (barycenter (2 * s + 10) f) Pm)) :=
    (measurable_targetEightProjectionForm (barycenter (2 * s + 10) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 8
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 10) f)))‖ ^ 2) =
        ENNReal.ofReal (targetEightProjectionForm (barycenter (2 * s + 10) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 8
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 10) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * s + 10) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * s + 10) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma targetEightSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ :=
    ((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
      (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 8 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 8 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          targetEightSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (targetEightSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using (targetEightSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 8 → Fin n,
        (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 8 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          targetEightPathAggregate (s := t)
            (barycenter (2 * t + 10) f) pm K) := by
      unfold targetEightPathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r0 hr0
      apply Finset.measurable_sum
      intro t0 ht0
      apply Finset.measurable_sum
      intro u0 hu0
      apply Finset.measurable_sum
      intro v0 hv0
      apply Finset.measurable_sum
      intro w0 hw0
      apply Finset.measurable_sum
      intro x0 hx0
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if targetEightPathIndex I p q r0 t0 u0 v0 w0 x0 = K then
            (1 : ℝ) else 0) := measurable_const
      exact (((((measurable_const.mul measurable_const).mul
        (heven (targetEightResidualIndex I p q r0 t0 u0 v0 w0 x0))).mul
          hind)))
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 4000000 in
lemma lintegral_targetEightProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * t + 10) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 8 : ℝ)⁻¹ * (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
                (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 10) f +
                (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 8 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 8 → Fin n,
      (targetEightPathAggregate (s := t) (barycenter (2 * t + 10) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact targetEightSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * t + 10) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact targetEightProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 10) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (targetEightProjectionForm (barycenter (2 * t + 10) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
              (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 10) f +
              (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact targetEightSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 8 : ℝ)⁻¹ * (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
                (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 10) f +
                (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f)))) := rfl

/-- The explicit constant in the target-eight bound at source degree `2t + 10`. -/
def targetEightSphereLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 8 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
        (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 10) : ℝ) +
        (2 * (t : ℝ) + 8) ^ 2 * (Nat.factorial (2 * t + 8) : ℝ))

set_option maxHeartbeats 1500000 in
/-- Eldan–Moshkovitz §6, source degree `2t + 10`, target level eight: for a uniform frame law `ν`
and a `0`-homogeneous `f ∈ L²(γⁿ)`, the frame average of the squared level-eight projection of
the restricted truncation is at most `targetEightSphereLowerConst t / (n (n + 2)) · ‖f‖₂²`. -/
theorem lintegral_levelProjL2_eight_even_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 8
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 10) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (targetEightSphereLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_eight_even_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_targetEightProjectionForm_sphere_le hn f hf hhom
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
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 10) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 8) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 10) f +
          (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f ≤
        (2 * (Nat.factorial (2 * t + 10) : ℝ) +
          (2 * (t : ℝ) + 8) ^ 2 *
            (Nat.factorial (2 * t + 8) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 8) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 10) f +
          (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f ≤
          2 * ((Nat.factorial (2 * t + 10) : ℝ) * N) +
            (2 * (t : ℝ) + 8) ^ 2 *
              ((Nat.factorial (2 * t + 8) : ℝ) * N) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hA (by norm_num))
          (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 10) : ℝ) +
          (2 * (t : ℝ) + 8) ^ 2 *
            (Nat.factorial (2 * t + 8) : ℝ)) * N := by
        ring
  have hconst :
      (Nat.factorial 8 : ℝ)⁻¹ *
          (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
          (D⁻¹ *
            ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
                (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              ((2 * (Nat.factorial (2 * t + 10) : ℝ) +
                (2 * (t : ℝ) + 8) ^ 2 *
                  (Nat.factorial (2 * t + 8) : ℝ)) * N))) =
        targetEightSphereLowerConst t / D * N := by
    dsimp [targetEightSphereLowerConst]
    ring
  calc
    (Nat.factorial 8 : ℝ)⁻¹ *
      (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
        (D⁻¹ *
          ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
              (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 10) f +
              (2 * (t : ℝ) + 8) ^ 2 * hsNormSqBarycenter (2 * t + 8) f))) ≤
      (Nat.factorial 8 : ℝ)⁻¹ *
        (Nat.factorial (2 * t + 10) : ℝ)⁻¹ ^ 2 *
        (D⁻¹ *
          ((((2 * t + 10) * (2 * t + 9) * (2 * t + 8) * (2 * t + 7) *
              (2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            ((2 * (Nat.factorial (2 * t + 10) : ℝ) +
              (2 * (t : ℝ) + 8) ^ 2 *
                (Nat.factorial (2 * t + 8) : ℝ)) * N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = targetEightSphereLowerConst t / D * N := by
      dsimp [D]
      rw [hconst]
    _ = targetEightSphereLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
      rw [hD, hN]

end
end UniqueGames.EldanMoshkovitz
