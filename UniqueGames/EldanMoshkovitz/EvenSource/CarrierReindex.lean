import UniqueGames.EldanMoshkovitz.EvenSource.Four

/-!
# Six-slot index reindexing for source degree `2s + 8`

A step in the even-source projection estimates of §6 of Eldan–Moshkovitz (ECCC TR20-093), for
source tensor degree `2s + 8`.

The source is a sum over a degree-`(2s+8)` index tuple `I` and six successively removed positions
of `I`, restricted by an indicator that the six selected entries equal a target tuple `K`
(`evenSixTargetAggregate`). `evenSixTargetAggregate_eq_inserted` removes the indicator: the sum
over `I` becomes a sum over residual tuples `R` of length `2s + 2`, with `I` rebuilt by inserting
`K` at the six positions. The source coefficient, the normal Hermite factor and the residual pair
product are unchanged. The reindexing is used by `UniqueGames.EldanMoshkovitz.EvenSource.SixSphere`
in the target-six projection estimate.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The six entries of `I : Fin (2s+8) → Fin n` selected by successively removing positions
`p, q, r, t, u, v` (each position indexing the tuple left after the previous removals). -/
def evenSixTargetPathIndex {n s : ℕ}
    (I : Fin (2 * s + 8) → Fin n) (p : Fin (2 * s + 8))
    (q : Fin (2 * s + 7)) (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) : Fin 6 → Fin n :=
  Fin.cases (I p) (fun j : Fin 5 =>
    Fin.cases ((Fin.removeNth p I) q) (fun j : Fin 4 =>
      Fin.cases ((Fin.removeNth q (Fin.removeNth p I)) r) (fun j : Fin 3 =>
        Fin.cases ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t)
          (fun j : Fin 2 =>
            Fin.cases ((Fin.removeNth t
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u)
              (fun _ : Fin 1 =>
                (Fin.removeNth u
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))))) v) j) j) j) j)

/-- The residual tuple of length `2s + 2` left after removing positions `p, q, r, t, u, v` from
`I`. -/
def evenSixTargetResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 8) → Fin n) (p : Fin (2 * s + 8))
    (q : Fin (2 * s + 7)) (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) : Fin (2 * s + 2) → Fin n :=
  Fin.removeNth v
    (Fin.removeNth u
      (Fin.removeNth t
        (Fin.removeNth r
          (Fin.removeNth q (Fin.removeNth p I)))))

/-- The six-slot aggregate at a target tuple `K`: the sum over all `I` and all position choices
`p, …, v` of `b I` times the normal Hermite coefficient and the pair product of the residual
tuple, restricted to those terms whose six selected entries equal `K`. -/
def evenSixTargetAggregate {n s : ℕ}
    (b : (Fin (2 * s + 8) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 6 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
    ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
      ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
        ∑ v : Fin (2 * s + 3),
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm
              (evenSixTargetResidualIndex I p q r t u v) *
            (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0)

/-- The tuple of length `2s + 8` obtained from a residual tuple `R` by inserting the entries of `K`
at positions `v, u, t, r, q, p` (innermost first); inverse to `evenSixTargetPathIndex` and
`evenSixTargetResidualIndex`. -/
def evenSixTargetInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3))
    (K : Fin 6 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    Fin (2 * s + 8) → Fin n :=
  p.insertNth (K 0)
    (q.insertNth (K 1)
      (r.insertNth (K 2)
        (t.insertNth (K 3)
          (u.insertNth (K 4)
            (v.insertNth (K 5) R)))))

lemma evenSixTargetInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3))
    (K : Fin 6 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenSixTargetPathIndex (evenSixTargetInsertedPath p q r t u v K R)
      p q r t u v = K := by
  funext j
  fin_cases j <;>
    simp [evenSixTargetPathIndex, evenSixTargetInsertedPath] <;> rfl

lemma evenSixTargetInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3))
    (K : Fin 6 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenSixTargetResidualIndex (evenSixTargetInsertedPath p q r t u v K R)
      p q r t u v = R := by
  simp [evenSixTargetResidualIndex, evenSixTargetInsertedPath]

set_option maxHeartbeats 12000000 in
/-- The six-slot aggregate without the indicator: a sum over position choices and residual tuples
`R` of `b` at the tuple obtained by inserting `K` into `R`. -/
lemma evenSixTargetAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 8) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 6 → Fin n) :
    evenSixTargetAggregate b pm K =
      ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
            ∑ R : Fin (2 * s + 2) → Fin n,
              b (evenSixTargetInsertedPath p q r t u v K R) *
                (normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold evenSixTargetAggregate
  have hsum (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
      (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
      (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3))
      (F : (Fin (2 * s + 8) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 8) → Fin n,
        F I *
          (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (evenSixTargetInsertedPath p q r t u v K R) := by
    let tset : Finset (Fin (2 * s + 8) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 8) → Fin n)).filter
        (fun I => evenSixTargetPathIndex I p q r t u v = K)
    have hfilter :
        (∑ I ∈ tset, F I) =
          ∑ I : Fin (2 * s + 8) → Fin n,
            F I * (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : evenSixTargetPathIndex I p q r t u v = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (evenSixTargetInsertedPath p q r t u v K R)) = ∑ I ∈ tset, F I := by
      refine Finset.sum_bij
        (fun R _ => evenSixTargetInsertedPath p q r t u v K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [tset, evenSixTargetInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have hres := congrArg
          (fun I => evenSixTargetResidualIndex I p q r t u v) h
        simpa [evenSixTargetInsertedPath_residual] using hres
      · intro I hI
        refine ⟨evenSixTargetResidualIndex I p q r t u v, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 6)
          simpa [evenSixTargetPathIndex, evenSixTargetInsertedPath] using h0.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h1 := congrFun hpath (1 : Fin 6)
            have hpath1 :
                evenSixTargetPathIndex I p q r t u v 1 =
                  (Fin.removeNth p I) q := by
              simp only [evenSixTargetPathIndex]
              rw [show (1 : Fin 6) = Fin.succ (0 : Fin 5) by rfl,
                Fin.cases_succ]
              rfl
            rw [hpath1] at h1
            exact h1.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h2 := congrFun hpath (2 : Fin 6)
              have hpath2 :
                  evenSixTargetPathIndex I p q r t u v 2 =
                    (Fin.removeNth q (Fin.removeNth p I)) r := by
                simp only [evenSixTargetPathIndex]
                rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) by rfl,
                  Fin.cases_succ]
                rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl,
                  Fin.cases_succ]
                rfl
              rw [hpath2] at h2
              exact h2.symm
            · apply (Fin.insertNth_eq_iff).2
              constructor
              · have h3 := congrFun hpath (3 : Fin 6)
                have hpath3 :
                    evenSixTargetPathIndex I p q r t u v 3 =
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I))) t := by
                  simp only [evenSixTargetPathIndex]
                  rw [show (3 : Fin 6) = Fin.succ (2 : Fin 5) by rfl,
                    Fin.cases_succ]
                  rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl,
                    Fin.cases_succ]
                  rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl,
                    Fin.cases_succ]
                  rfl
                rw [hpath3] at h3
                exact h3.symm
              · apply (Fin.insertNth_eq_iff).2
                constructor
                · have h4 := congrFun hpath (4 : Fin 6)
                  have hpath4 :
                      evenSixTargetPathIndex I p q r t u v 4 =
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u := by
                    simp only [evenSixTargetPathIndex]
                    rw [show (4 : Fin 6) = Fin.succ (3 : Fin 5) by rfl,
                      Fin.cases_succ]
                    rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl,
                      Fin.cases_succ]
                    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl,
                      Fin.cases_succ]
                    rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl,
                      Fin.cases_succ]
                    rfl
                  rw [hpath4] at h4
                  exact h4.symm
                · apply (Fin.insertNth_eq_iff).2
                  constructor
                  · have h5 := congrFun hpath (5 : Fin 6)
                    have hpath5 :
                        evenSixTargetPathIndex I p q r t u v 5 =
                          (Fin.removeNth u
                            (Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I))))) v := by
                      simp only [evenSixTargetPathIndex]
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
                    rw [hpath5] at h5
                    exact h5.symm
                  · simp [evenSixTargetResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
        ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
          ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
            ∑ v : Fin (2 * s + 3),
              b I * normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm
                  (evenSixTargetResidualIndex I p q r t u v) *
                (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
            ∑ I : Fin (2 * s + 8) → Fin n,
              b I * normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm
                  (evenSixTargetResidualIndex I p q r t u v) *
                (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0) := by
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
    _ = ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
            ∑ R : Fin (2 * s + 2) → Fin n,
              b (evenSixTargetInsertedPath p q r t u v K R) *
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
      rw [hsum p q r t u v (fun I =>
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (evenSixTargetResidualIndex I p q r t u v))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [evenSixTargetInsertedPath_residual]
      ring

end
end UniqueGames.EldanMoshkovitz
