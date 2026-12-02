import UniqueGames.EldanMoshkovitz.OddSource.Seven
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# Target-level-seven sphere estimate, source level `2*s+9`

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093), for source level `2*s+9` and target level seven,
continuing `UniqueGames.EldanMoshkovitz.OddSource.Seven`.

The seven-fold slot sum over a source tuple is first reindexed as a sum over seven insertion
positions and a residual tuple of length `2*s+2` (`oddSevenPathAggregate_eq_inserted`,
`oddSevenPathAggregate_barycenter_eq_canonical`). The squared level-7 norm then becomes the
finite form `oddSevenProjectionForm`, which is transported from the uniform frame law to the
sphere (`lintegral_levelProjL2_seven_odd_frame_eq_sphere`) and bounded there by the sphere fourth
moment and the diagonal trace. The result, `lintegral_levelProjL2_seven_odd_frame_le`, bounds the
frame average of `‖(f^{=2s+9}|_V)^{=7}‖²` by `oddSevenSphereLowerConst s / (n (n+2)) · ‖f‖₂²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz
noncomputable section

/-- The seven entries of `I` removed at slots `p, q, r, t, u, v, w` (each slot indexing the
tuple left after the previous removals), as a tuple of length seven. -/
def oddSevenPathIndex {n s : ℕ}
    (I : Fin (2 * s + 9) → Fin n) (p : Fin (2 * s + 9))
    (q : Fin (2 * s + 8)) (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3)) :
    Fin 7 → Fin n :=
  Fin.cases (I p) (fun j : Fin 6 =>
    Fin.cases ((Fin.removeNth p I) q) (fun j : Fin 5 =>
      Fin.cases ((Fin.removeNth q (Fin.removeNth p I)) r) (fun j : Fin 4 =>
        Fin.cases ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t)
          (fun j : Fin 3 =>
            Fin.cases ((Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I)))) u)
              (fun j : Fin 2 =>
                Fin.cases ((Fin.removeNth u
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))))) v)
                  (fun _ : Fin 1 =>
                    (Fin.removeNth v
                      (Fin.removeNth u
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))))) w) j) j) j) j) j)

/-- The residual tuple of length `2 * s + 2` left after removing slots `p, …, w` from `I`. -/
def oddSevenResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 9) → Fin n) (p : Fin (2 * s + 9))
    (q : Fin (2 * s + 8)) (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3)) :
    Fin (2 * s + 2) → Fin n :=
  Fin.removeNth w
    (Fin.removeNth v
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r
            (Fin.removeNth q (Fin.removeNth p I))))))

/-- The seven-slot aggregate at a target tuple `K`: the sum over source tuples `I` and slots
`p, …, w` with removed entries `K` of `b I`, the normal coefficient
`normalEvenHermiteCoeff (s + 1)`, and `evenPairProductOfProjTwo pm` at the residual tuple. -/
def oddSevenPathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 9) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 7 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
    ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
      ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
        ∑ v : Fin (2 * s + 4), ∑ w : Fin (2 * s + 3),
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm
              (oddSevenResidualIndex I p q r t u v w) *
            (if oddSevenPathIndex I p q r t u v w = K then 1 else 0)

/-- The source tuple obtained by inserting `K 6, K 5, …, K 0` into the residual tuple `R` at
positions `w, v, …, p`; it inverts `oddSevenPathIndex` and `oddSevenResidualIndex`. -/
def oddSevenInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
    (K : Fin 7 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    Fin (2 * s + 9) → Fin n :=
  p.insertNth (K 0)
    (q.insertNth (K 1)
      (r.insertNth (K 2)
        (t.insertNth (K 3)
          (u.insertNth (K 4)
            (v.insertNth (K 5)
              (w.insertNth (K 6) R))))))

lemma oddSevenInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
    (K : Fin 7 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    oddSevenPathIndex (oddSevenInsertedPath p q r t u v w K R)
      p q r t u v w = K := by
  funext j
  fin_cases j <;>
    simp [oddSevenPathIndex, oddSevenInsertedPath] <;> rfl

lemma oddSevenInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
    (K : Fin 7 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    oddSevenResidualIndex (oddSevenInsertedPath p q r t u v w K R)
      p q r t u v w = R := by
  simp [oddSevenResidualIndex, oddSevenInsertedPath]

set_option maxHeartbeats 15000000 in
lemma oddSevenPathAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 9) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 7 → Fin n) :
    oddSevenPathAggregate b pm K =
      ∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
        ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
          ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
            ∑ w : Fin (2 * s + 3), ∑ R : Fin (2 * s + 2) → Fin n,
              b (oddSevenInsertedPath p q r t u v w K R) *
                (normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold oddSevenPathAggregate
  have hsum (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
      (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
      (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
      (F : (Fin (2 * s + 9) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 9) → Fin n,
        F I * (if oddSevenPathIndex I p q r t u v w = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (oddSevenInsertedPath p q r t u v w K R) := by
    let tset : Finset (Fin (2 * s + 9) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 9) → Fin n)).filter
        (fun I => oddSevenPathIndex I p q r t u v w = K)
    have hfilter :
        (∑ I ∈ tset, F I) =
          ∑ I : Fin (2 * s + 9) → Fin n,
            F I * (if oddSevenPathIndex I p q r t u v w = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : oddSevenPathIndex I p q r t u v w = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (oddSevenInsertedPath p q r t u v w K R)) = ∑ I ∈ tset, F I := by
      refine Finset.sum_bij
        (fun R _ => oddSevenInsertedPath p q r t u v w K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [tset, oddSevenInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have hres := congrArg
          (fun I => oddSevenResidualIndex I p q r t u v w) h
        simpa [oddSevenInsertedPath_residual] using hres
      · intro I hI
        refine ⟨oddSevenResidualIndex I p q r t u v w, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 7)
          simpa [oddSevenPathIndex, oddSevenInsertedPath] using h0.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h1 := congrFun hpath (1 : Fin 7)
            have hpath1 :
                oddSevenPathIndex I p q r t u v w 1 =
                  (Fin.removeNth p I) q := by
              simp only [oddSevenPathIndex]
              rw [show (1 : Fin 7) = Fin.succ (0 : Fin 6) by rfl,
                Fin.cases_succ]
              rfl
            rw [hpath1] at h1
            exact h1.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h2 := congrFun hpath (2 : Fin 7)
              have hpath2 :
                  oddSevenPathIndex I p q r t u v w 2 =
                    (Fin.removeNth q (Fin.removeNth p I)) r := by
                simp only [oddSevenPathIndex]
                rw [show (2 : Fin 7) = Fin.succ (1 : Fin 6) by rfl,
                  Fin.cases_succ]
                rw [show (1 : Fin 6) = Fin.succ (0 : Fin 5) by rfl,
                  Fin.cases_succ]
                rfl
              rw [hpath2] at h2
              exact h2.symm
            · apply (Fin.insertNth_eq_iff).2
              constructor
              · have h3 := congrFun hpath (3 : Fin 7)
                have hpath3 :
                    oddSevenPathIndex I p q r t u v w 3 =
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I))) t := by
                  simp only [oddSevenPathIndex]
                  rw [show (3 : Fin 7) = Fin.succ (2 : Fin 6) by rfl,
                    Fin.cases_succ]
                  rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) by rfl,
                    Fin.cases_succ]
                  rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl,
                    Fin.cases_succ]
                  rfl
                rw [hpath3] at h3
                exact h3.symm
              · apply (Fin.insertNth_eq_iff).2
                constructor
                · have h4 := congrFun hpath (4 : Fin 7)
                  have hpath4 :
                      oddSevenPathIndex I p q r t u v w 4 =
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u := by
                    simp only [oddSevenPathIndex]
                    rw [show (4 : Fin 7) = Fin.succ (3 : Fin 6) by rfl,
                      Fin.cases_succ]
                    rw [show (3 : Fin 6) = Fin.succ (2 : Fin 5) by rfl,
                      Fin.cases_succ]
                    rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl,
                      Fin.cases_succ]
                    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl,
                      Fin.cases_succ]
                    rfl
                  rw [hpath4] at h4
                  exact h4.symm
                · apply (Fin.insertNth_eq_iff).2
                  constructor
                  · have h5 := congrFun hpath (5 : Fin 7)
                    have hpath5 :
                        oddSevenPathIndex I p q r t u v w 5 =
                          (Fin.removeNth u
                            (Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I))))) v := by
                      simp only [oddSevenPathIndex]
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
                    rw [hpath5] at h5
                    exact h5.symm
                  · apply (Fin.insertNth_eq_iff).2
                    constructor
                    · have h6 := congrFun hpath (6 : Fin 7)
                      have hpath6 :
                          oddSevenPathIndex I p q r t u v w 6 =
                            (Fin.removeNth v
                              (Fin.removeNth u
                                (Fin.removeNth t
                                  (Fin.removeNth r
                                    (Fin.removeNth q
                                      (Fin.removeNth p I)))))) w := by
                        simp only [oddSevenPathIndex]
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
                      rw [hpath6] at h6
                      exact h6.symm
                    · simp [oddSevenResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
        ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
          ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
            ∑ v : Fin (2 * s + 4), ∑ w : Fin (2 * s + 3),
              b I * normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm
                  (oddSevenResidualIndex I p q r t u v w) *
                (if oddSevenPathIndex I p q r t u v w = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
        ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
          ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
            ∑ w : Fin (2 * s + 3), ∑ I : Fin (2 * s + 9) → Fin n,
              b I * normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm
                  (oddSevenResidualIndex I p q r t u v w) *
                (if oddSevenPathIndex I p q r t u v w = K then 1 else 0) := by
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
    _ = ∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
        ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
          ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
            ∑ w : Fin (2 * s + 3), ∑ R : Fin (2 * s + 2) → Fin n,
              b (oddSevenInsertedPath p q r t u v w K R) *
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
      rw [hsum p q r t u v w (fun I =>
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (oddSevenResidualIndex I p q r t u v w))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [oddSevenInsertedPath_residual]
      ring

/-- The positions `7, …, 2 * s + 8` of the residual entries in the canonical source tuple. -/
def oddSevenTailSlotGeneral {s : ℕ} : Fin (2 * s + 2) → Fin (2 * s + 9) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 7 j)

/-- The bijection `σ` of source positions with
`oddSevenInsertedPath p q r t u v w K R = oddSevenCanonicalPath K R ∘ σ`
(`oddSevenInsertedPath_eq_canonical_comp`). -/
def oddSevenTransportSlotGeneral {s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4))
    (w : Fin (2 * s + 3)) : Fin (2 * s + 9) → Fin (2 * s + 9) :=
  @Fin.insertNth (2 * s + 8)
      (fun _ : Fin (2 * s + 9) => Fin (2 * s + 9)) p
      (0 : Fin (2 * s + 9))
    (@Fin.insertNth (2 * s + 7)
      (fun _ : Fin (2 * s + 8) => Fin (2 * s + 9)) q
      (1 : Fin (2 * s + 9))
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 9)) r
        (2 : Fin (2 * s + 9))
        (@Fin.insertNth (2 * s + 5)
          (fun _ : Fin (2 * s + 6) => Fin (2 * s + 9)) t
          (3 : Fin (2 * s + 9))
          (@Fin.insertNth (2 * s + 4)
            (fun _ : Fin (2 * s + 5) => Fin (2 * s + 9)) u
            (4 : Fin (2 * s + 9))
            (@Fin.insertNth (2 * s + 3)
              (fun _ : Fin (2 * s + 4) => Fin (2 * s + 9)) v
              (5 : Fin (2 * s + 9))
              (@Fin.insertNth (2 * s + 2)
                (fun _ : Fin (2 * s + 3) => Fin (2 * s + 9)) w
                (6 : Fin (2 * s + 9))
                (oddSevenTailSlotGeneral (s := s))))))))

/-- The canonical source tuple `(K 0, …, K 6, R)`: the target entries first, then the residual. -/
def oddSevenCanonicalPath {n s : ℕ} (K : Fin 7 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 9) → Fin n :=
  (0 : Fin (2 * s + 9)).insertNth (K 0)
    ((0 : Fin (2 * s + 8)).insertNth (K 1)
      ((0 : Fin (2 * s + 7)).insertNth (K 2)
        ((0 : Fin (2 * s + 6)).insertNth (K 3)
          ((0 : Fin (2 * s + 5)).insertNth (K 4)
            ((0 : Fin (2 * s + 4)).insertNth (K 5)
              ((0 : Fin (2 * s + 3)).insertNth (K 6) R))))))

lemma oddSevenTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4))
    (w : Fin (2 * s + 3)) :
    Function.Injective (oddSevenTransportSlotGeneral p q r t u v w) := by
  have htail : Function.Injective (oddSevenTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [oddSevenTailSlotGeneral] using hv
  have htail_gt (j : Fin (2 * s + 2)) :
      6 < (oddSevenTailSlotGeneral (s := s) j).val := by
    simp [oddSevenTailSlotGeneral, Fin.natAdd]
    omega
  have hval6 : ((6 : Fin (2 * s + 9)).val) = 6 := by
    change 6 % (2 * s + 9) = 6
    exact Nat.mod_eq_of_lt (by omega)
  have hval5 : ((5 : Fin (2 * s + 9)).val) = 5 := by
    change 5 % (2 * s + 9) = 5
    exact Nat.mod_eq_of_lt (by omega)
  have hval4 : ((4 : Fin (2 * s + 9)).val) = 4 := by
    change 4 % (2 * s + 9) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hval3 : ((3 : Fin (2 * s + 9)).val) = 3 := by
    change 3 % (2 * s + 9) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hval2 : ((2 : Fin (2 * s + 9)).val) = 2 := by
    change 2 % (2 * s + 9) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hval1 : ((1 : Fin (2 * s + 9)).val) = 1 := by
    change 1 % (2 * s + 9) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval0 : ((0 : Fin (2 * s + 9)).val) = 0 := by
    change 0 % (2 * s + 9) = 0
    simp
  have hval_ne {a b : Fin (2 * s + 9)} (h : a.val ≠ b.val) : a ≠ b := by
    intro hab
    exact h (congrArg Fin.val hab)
  have htail_ne (y : Fin (2 * s + 9)) (hy : y.val < 7) (j : Fin (2 * s + 2)) :
      oddSevenTailSlotGeneral (s := s) j ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    omega
  have insert_ne {n : ℕ} (p0 : Fin (n + 1))
      (x y : Fin (2 * s + 9)) (g : Fin n → Fin (2 * s + 9))
      (hxy : x ≠ y) (hg : ∀ i, g i ≠ y) (j : Fin (n + 1)) :
      @Fin.insertNth n (fun _ : Fin (n + 1) => Fin (2 * s + 9)) p0 x g j ≠ y := by
    exact insertNth_ne_of_ne_of_ne p0 x y g hxy hg j
  have hS6 : Function.Injective
      (@Fin.insertNth (2 * s + 2)
        (fun _ : Fin (2 * s + 3) => Fin (2 * s + 9)) w
        (6 : Fin (2 * s + 9)) (oddSevenTailSlotGeneral (s := s))) := by
    exact insertNth_injective_of_injective w 6
      (oddSevenTailSlotGeneral (s := s)) htail (htail_ne (6 : Fin (2 * s + 9))
        (by rw [hval6]; omega))
  have hS6_ne (y : Fin (2 * s + 9)) (hy : y.val < 6) (j : Fin (2 * s + 3)) :
      (@Fin.insertNth (2 * s + 2)
        (fun _ : Fin (2 * s + 3) => Fin (2 * s + 9)) w
        (6 : Fin (2 * s + 9)) (oddSevenTailSlotGeneral (s := s))) j ≠ y := by
    apply insert_ne w (6 : Fin (2 * s + 9)) y
      (oddSevenTailSlotGeneral (s := s))
    · apply hval_ne
      rw [hval6]
      omega
    · exact fun i => htail_ne y (by omega) i
  let S6 : Fin (2 * s + 3) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 2)
      (fun _ : Fin (2 * s + 3) => Fin (2 * s + 9)) w
      (6 : Fin (2 * s + 9)) (oddSevenTailSlotGeneral (s := s))
  have hS5 : Function.Injective
      (@Fin.insertNth (2 * s + 3)
        (fun _ : Fin (2 * s + 4) => Fin (2 * s + 9)) v
        (5 : Fin (2 * s + 9)) S6) := by
    exact insertNth_injective_of_injective v 5 S6 hS6
      (fun j => hS6_ne (5 : Fin (2 * s + 9)) (by rw [hval5]; omega) j)
  have hS5_ne (y : Fin (2 * s + 9)) (hy : y.val < 5) (j : Fin (2 * s + 4)) :
      (@Fin.insertNth (2 * s + 3)
        (fun _ : Fin (2 * s + 4) => Fin (2 * s + 9)) v
        (5 : Fin (2 * s + 9)) S6) j ≠ y := by
    apply insert_ne v (5 : Fin (2 * s + 9)) y S6
    · apply hval_ne
      rw [hval5]
      omega
    · exact fun i => hS6_ne y (by omega) i
  let S5 : Fin (2 * s + 4) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 3)
      (fun _ : Fin (2 * s + 4) => Fin (2 * s + 9)) v
      (5 : Fin (2 * s + 9)) S6
  have hS4 : Function.Injective
      (@Fin.insertNth (2 * s + 4)
        (fun _ : Fin (2 * s + 5) => Fin (2 * s + 9)) u
        (4 : Fin (2 * s + 9)) S5) := by
    exact insertNth_injective_of_injective u 4 S5 hS5
      (fun j => hS5_ne (4 : Fin (2 * s + 9)) (by rw [hval4]; omega) j)
  have hS4_ne (y : Fin (2 * s + 9)) (hy : y.val < 4) (j : Fin (2 * s + 5)) :
      (@Fin.insertNth (2 * s + 4)
        (fun _ : Fin (2 * s + 5) => Fin (2 * s + 9)) u
        (4 : Fin (2 * s + 9)) S5) j ≠ y := by
    apply insert_ne u (4 : Fin (2 * s + 9)) y S5
    · apply hval_ne
      rw [hval4]
      omega
    · exact fun i => hS5_ne y (by omega) i
  let S4 : Fin (2 * s + 5) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 9)) u
      (4 : Fin (2 * s + 9)) S5
  have hS3 : Function.Injective
      (@Fin.insertNth (2 * s + 5)
        (fun _ : Fin (2 * s + 6) => Fin (2 * s + 9)) t
        (3 : Fin (2 * s + 9)) S4) := by
    exact insertNth_injective_of_injective t 3 S4 hS4
      (fun j => hS4_ne (3 : Fin (2 * s + 9)) (by rw [hval3]; omega) j)
  have hS3_ne (y : Fin (2 * s + 9)) (hy : y.val < 3) (j : Fin (2 * s + 6)) :
      (@Fin.insertNth (2 * s + 5)
        (fun _ : Fin (2 * s + 6) => Fin (2 * s + 9)) t
        (3 : Fin (2 * s + 9)) S4) j ≠ y := by
    apply insert_ne t (3 : Fin (2 * s + 9)) y S4
    · apply hval_ne
      rw [hval3]
      omega
    · exact fun i => hS4_ne y (by omega) i
  let S3 : Fin (2 * s + 6) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 9)) t
      (3 : Fin (2 * s + 9)) S4
  have hS2 : Function.Injective
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 9)) r
        (2 : Fin (2 * s + 9)) S3) := by
    exact insertNth_injective_of_injective r 2 S3 hS3
      (fun j => hS3_ne (2 : Fin (2 * s + 9)) (by rw [hval2]; omega) j)
  have hS2_ne (y : Fin (2 * s + 9)) (hy : y.val < 2) (j : Fin (2 * s + 7)) :
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 9)) r
        (2 : Fin (2 * s + 9)) S3) j ≠ y := by
    apply insert_ne r (2 : Fin (2 * s + 9)) y S3
    · apply hval_ne
      rw [hval2]
      omega
    · exact fun i => hS3_ne y (by omega) i
  let S2 : Fin (2 * s + 7) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 6)
      (fun _ : Fin (2 * s + 7) => Fin (2 * s + 9)) r
      (2 : Fin (2 * s + 9)) S3
  let S1 : Fin (2 * s + 8) → Fin (2 * s + 9) :=
    @Fin.insertNth (2 * s + 7)
      (fun _ : Fin (2 * s + 8) => Fin (2 * s + 9)) q
      (1 : Fin (2 * s + 9)) S2
  have hS1 : Function.Injective
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 9)) q
        (1 : Fin (2 * s + 9)) S2) := by
    exact insertNth_injective_of_injective q 1 S2 hS2
      (fun j => hS2_ne (1 : Fin (2 * s + 9)) (by rw [hval1]; omega) j)
  have hS1_ne_zero : ∀ j : Fin (2 * s + 8),
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 9)) q
        (1 : Fin (2 * s + 9)) S2) j ≠ (0 : Fin (2 * s + 9)) := by
    intro j
    apply insert_ne q (1 : Fin (2 * s + 9)) (0 : Fin (2 * s + 9)) S2
    · apply hval_ne
      rw [hval1, hval0]
      omega
    · exact fun i => hS2_ne (0 : Fin (2 * s + 9)) (by rw [hval0]; omega) i
  have hfinal : Function.Injective
      (@Fin.insertNth (2 * s + 8)
        (fun _ : Fin (2 * s + 9) => Fin (2 * s + 9)) p
        (0 : Fin (2 * s + 9)) S1) :=
    insertNth_injective_of_injective p 0 S1 hS1 hS1_ne_zero
  simpa [oddSevenTransportSlotGeneral, S1, S2, S3, S4, S5, S6] using hfinal

lemma oddSevenInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
    (K : Fin 7 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    oddSevenInsertedPath p q r t u v w K R =
      oddSevenCanonicalPath K R ∘ oddSevenTransportSlotGeneral p q r t u v w := by
  let S : Fin (2 * s + 9) → Fin n := oddSevenCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, oddSevenCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, oddSevenCanonicalPath]
  have h2 : S 2 = K 2 := by simp [S, oddSevenCanonicalPath]; rfl
  have h3 : S 3 = K 3 := by simp [S, oddSevenCanonicalPath]; rfl
  have h4 : S 4 = K 4 := by simp [S, oddSevenCanonicalPath]; rfl
  have h5 : S 5 = K 5 := by simp [S, oddSevenCanonicalPath]; rfl
  have h6 : S 6 = K 6 := by simp [S, oddSevenCanonicalPath]; rfl
  have htail_index (j : Fin (2 * s + 2)) :
      oddSevenTailSlotGeneral (s := s) j =
        Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
          (Fin.succ j)))))) := by
    apply Fin.ext
    simp [oddSevenTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ oddSevenTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, oddSevenCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
      (u.insertNth 4 (v.insertNth 5
        (w.insertNth 6 (oddSevenTailSlotGeneral (s := s))))))))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (r.insertNth 2 (t.insertNth 3 (u.insertNth 4
      (v.insertNth 5 (w.insertNth 6 (oddSevenTailSlotGeneral (s := s)))))))
  have hcomp3 := evenTwo_comp_insertNth S r 2
    (t.insertNth 3 (u.insertNth 4
      (v.insertNth 5 (w.insertNth 6 (oddSevenTailSlotGeneral (s := s))))))
  have hcomp4 := evenTwo_comp_insertNth S t 3
    (u.insertNth 4 (v.insertNth 5 (w.insertNth 6
      (oddSevenTailSlotGeneral (s := s)))))
  have hcomp5 := evenTwo_comp_insertNth S u 4
    (v.insertNth 5 (w.insertNth 6 (oddSevenTailSlotGeneral (s := s))))
  have hcomp6 := evenTwo_comp_insertNth S v 5
    (w.insertNth 6 (oddSevenTailSlotGeneral (s := s)))
  have hcomp7 := evenTwo_comp_insertNth S w 6
    (oddSevenTailSlotGeneral (s := s))
  calc
    oddSevenInsertedPath p q r t u v w K R =
        p.insertNth (S 0)
          (q.insertNth (S 1)
            (r.insertNth (S 2)
              (t.insertNth (S 3)
                (u.insertNth (S 4)
                  (v.insertNth (S 5)
                    (w.insertNth (S 6)
                      (S ∘ oddSevenTailSlotGeneral (s := s)))))))) := by
      simp [oddSevenInsertedPath, h0, h1, h2, h3, h4, h5, h6, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
          (u.insertNth 4 (v.insertNth 5
            (w.insertNth 6 (oddSevenTailSlotGeneral (s := s)))))))) := by
      rw [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5, hcomp6, hcomp7]
    _ = oddSevenCanonicalPath K R ∘
        oddSevenTransportSlotGeneral p q r t u v w := by rfl

lemma barycenter_oddSevenInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
    (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
    (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4)) (w : Fin (2 * s + 3))
    (K : Fin 7 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 9) f (oddSevenInsertedPath p q r t u v w K R) =
      barycenter (2 * s + 9) f (oddSevenCanonicalPath K R) := by
  rw [oddSevenInsertedPath_eq_canonical_comp]
  simpa [oddSevenTransportSlotGeneral,
    oddSevenTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (oddSevenTransportSlotGeneral p q r t u v w)
        (Finite.injective_iff_bijective.1
          (oddSevenTransportSlotGeneral_injective p q r t u v w)))
      f (oddSevenCanonicalPath K R))

/-- For a barycenter source tensor, the seven-slot aggregate at `K` is the falling factorial
`(2s+9)(2s+8)⋯(2s+3)` times the sum over residual tuples `R` of the barycenter at `(K, R)`, the
normal coefficient and `evenPairProductOfProjTwo pm R`. -/
lemma oddSevenPathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 7 → Fin n) :
    oddSevenPathAggregate (barycenter (2 * s + 9) f) pm K =
      ((2 * s + 9) * (2 * s + 8) * (2 * s + 7) * (2 * s + 6) *
          (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 9) f (oddSevenCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [oddSevenPathAggregate_eq_inserted]
  simp_rw [barycenter_oddSevenInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 9) f (oddSevenCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
      ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
        ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
          ∑ w : Fin (2 * s + 3), ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 9) * (2 * s + 8) * (2 * s + 7) * (2 * s + 6) *
        (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) * ∑ R, F R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The source tuple `(K 0, …, K 6, i, j, U)` of length `2 * t + 9`: the target tuple, the two
sphere slots `i, j`, then the residual tuple `U`. -/
def oddSevenSpherePath {n t : ℕ} (K : Fin 7 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 9) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2) (Fin.cons (K 3)
    (Fin.cons (K 4) (Fin.cons (K 5) (Fin.cons (K 6)
      (Fin.cons i (Fin.cons j U))))))))

/-- For fixed `K, U`, the `n × n` matrix `(i, j) ↦ b_{2t+9}(f)` at the source tuple
`oddSevenSpherePath K i j U`. -/
def oddSevenSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 9) f (oddSevenSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ) / 2` of `oddSevenSphereSliceMatrix`. -/
def oddSevenSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (oddSevenSphereSliceMatrix f K U i j +
      oddSevenSphereSliceMatrix f K U j i) / 2

lemma oddSevenSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 7 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (oddSevenSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [oddSevenSphereSymSliceMatrix]
  ring

lemma oddSevenSpherePath_eq_canonical {n t : ℕ} (K : Fin 7 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    oddSevenCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      oddSevenSpherePath K i j U := by
  simp [oddSevenCanonicalPath, oddSevenSpherePath, Fin.insertNth_zero']

lemma oddSevenSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 7 → Fin n) :
    oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
        (projPerpMatrix θ) K =
      ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
          (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddSevenSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := oddSevenPathAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  rw [hcollapse]
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 9) f (oddSevenCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
      (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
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
            oddSevenSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      oddSevenSphereSliceMatrix f K U i j * θ i * θ j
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
      rw [oddSevenSpherePath_eq_canonical]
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
      simp [oddSevenSphereSliceMatrix]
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
    ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
        (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
        (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              oddSevenSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = _ := by ring

lemma oddSevenSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 7 → Fin n) :
    (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
          (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [oddSevenSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddSevenSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenFourSphere_sum_quadratic_sym]
    simp [oddSevenSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenFourSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

lemma oddSevenSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 7 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 7) *
        barycenter (2 * t + 7) f
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5)) (K 6)) := by
  have hdiag : ∀ i : Fin n,
      oddSevenSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 9) f (oddSevenSpherePath K i i U) := by
    intro i
    dsimp [oddSevenSphereSymSliceMatrix, oddSevenSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 8) → Fin n) :
      barycenter (2 * t + 9) f (Fin.cons a R) =
        barycenter (2 * t + 9) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 8) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 9) f (oddSevenSpherePath K i i U) =
        barycenter (2 * t + 9) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5))
                (K 6)))) := by
    dsimp [oddSevenSpherePath]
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
  simp_rw [hdiag, hrot]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 7) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5)) (K 6))
  rw [htrace]
  push_cast
  ring

set_option maxHeartbeats 5000000 in
lemma oddSevenSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddSevenSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 9) f := by
  classical
  have hcons {k : ℕ} (G : (Fin (k + 1) → Fin n) → ℝ) :
      (∑ I : Fin (k + 1) → Fin n, G I) =
        ∑ a : Fin n, ∑ J : Fin k → Fin n, G (Fin.cons a J) := by
    simpa using (sum_cons_index (k := k) (n := n) G)
  let F : (Fin 7 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (oddSevenSphereSliceMatrix f K U i j) ^ 2
  have hK :
      (∑ K : Fin 7 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n,
            ∑ K0 : Fin 0 → Fin n,
              F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6 K0))))))) := by
    rw [hcons]
    simp_rw [hcons]
  have hnormal :
      hsNormSqBarycenter (2 * t + 9) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                (barycenter (2 * t + 9) f
                  (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                    (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                      (Fin.cons i (Fin.cons j U)))))))))) ^ 2 := by
    let B : (Fin (2 * t + 9) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 9) f I) ^ 2
    unfold hsNormSqBarycenter
    rw [hcons]
    simp_rw [hcons]
  change (∑ K : Fin 7 → Fin n, F K) = _
  rw [hK]
  simp only [F]
  simp
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n,
          ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (barycenter (2 * t + 9) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons i (Fin.cons j U)))))))))) ^ 2) =
      ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ k6 : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 9) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
                  (Fin.cons i (Fin.cons j U)))))))))) ^ 2 := by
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
    exact (evenFourSphere_sum_comm₃
      (fun i j U =>
        (barycenter (2 * t + 9) f
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
            (Fin.cons k4 (Fin.cons k5 (Fin.cons k6
              (Fin.cons i (Fin.cons j U)))))))))) ^ 2)).symm
  exact horder.trans hnormal.symm

lemma oddSevenSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddSevenSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 9) f := by
  classical
  rw [← oddSevenSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (oddSevenSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((oddSevenSphereSliceMatrix f K U i j) ^ 2 +
          (oddSevenSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [oddSevenSphereSymSliceMatrix]
    nlinarith [sq_nonneg (oddSevenSphereSliceMatrix f K U i j -
      oddSevenSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((oddSevenSphereSliceMatrix f K U i j) ^ 2 +
          (oddSevenSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (oddSevenSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (oddSevenSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (oddSevenSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((oddSevenSphereSliceMatrix f K U i j) ^ 2 +
            (oddSevenSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (oddSevenSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((oddSevenSphereSliceMatrix f K U i j) ^ 2 +
            (oddSevenSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (oddSevenSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

set_option maxHeartbeats 5000000 in
lemma oddSevenSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f := by
  classical
  have hsnoc {k : ℕ} (G : (Fin (k + 1) → Fin n) → ℝ) :
      (∑ I : Fin (k + 1) → Fin n, G I) =
        ∑ a : Fin n, ∑ J : Fin k → Fin n, G (Fin.snoc J a) := by
    simpa using (sum_snoc_index (K := k) (n := n) G)
  have hmass :
      hsNormSqBarycenter (2 * t + 7) f =
        ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              (barycenter (2 * t + 7) f
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                  (Fin.snoc U k0) k1) k2) k3) k4) k5) k6)) ^ 2 := by
    let B : (Fin (2 * t + 7) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 7) f I) ^ 2
    unfold hsNormSqBarycenter
    rw [hsnoc]
    simp_rw [hsnoc]
  simp_rw [oddSevenSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq]
  let c : ℝ := 2 * (t : ℝ) + 7
  let G : (Fin 7 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n,
      (c * barycenter (2 * t + 7) f
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5))
          (K 6))) ^ 2
  have hK :
      (∑ K : Fin 7 → Fin n, G K) =
        ∑ k6 : Fin n, ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ K0 : Fin 0 → Fin n,
              G (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc K0 k0) k1) k2) k3) k4) k5) k6) := by
    rw [hsnoc]
    simp_rw [hsnoc]
  have hcoord0 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 0 = x0 := by
    rfl
  have hcoord1 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 1 = x1 := by
    rfl
  have hcoord2 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 2 = x2 := by
    rfl
  have hcoord3 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 3 = x3 := by
    rfl
  have hcoord4 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 4 = x4 := by
    rfl
  have hcoord5 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 5 = x5 := by
    rfl
  have hcoord6 (x0 x1 x2 x3 x4 x5 x6 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc K0 x0) x1) x2) x3) x4) x5) x6 : Fin 7 → Fin n) 6 = x6 := by
    rfl
  change (∑ K : Fin 7 → Fin n, G K) = _
  rw [hK]
  simp only [G]
  simp only [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4, hcoord5, hcoord6]
  simp
  rw [hmass]
  simp only [c, mul_pow]
  simp [Finset.mul_sum]

set_option maxHeartbeats 5000000 in
lemma oddSevenSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
            (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 9) f +
            (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ := ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
      (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (oddSevenSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddSevenSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 7 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          oddSevenPathAggregate (s := t)
            (barycenter (2 * t + 9) f) pm K) := by
      unfold oddSevenPathAggregate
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
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if oddSevenPathIndex I p q r0 t0 u0 v0 w0 = K then (1 : ℝ) else 0) :=
        measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (oddSevenResidualIndex I p q r0 t0 u0 v0 w0))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  have hleft : Integrable (fun θ : Fin n → ℝ => ∑ K : Fin 7 → Fin n,
      (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
        (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (oddSevenSphereSymSliceMatrix f K U)
      (oddSevenSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2) := by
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
  have hfactor (H : (Fin 7 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 7 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 7 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddSevenSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 7 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddSevenSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 9) f +
          (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f := by
    rw [hfactor2, oddSevenSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (oddSevenSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (oddSevenSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, oddSevenSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 9) f +
            (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
            (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 9) f +
            (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)) := by
      dsimp [a, c]
      ring

set_option maxHeartbeats 9000000 in
lemma oddSevenPathAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 9) → Fin n) → ℝ)
    (J : Fin 7 → Fin m) :
    ∑ I : Fin (2 * s + 9) → Fin n, b I *
        (∑ p : Fin (2 * s + 9), A (J 0) (I p) *
          (∑ q : Fin (2 * s + 8), A (J 1) ((Fin.removeNth p I) q) *
            (∑ r : Fin (2 * s + 7), A (J 2)
              ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (2 * s + 6), A (J 3)
                ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                (∑ u : Fin (2 * s + 5), A (J 4)
                  ((Fin.removeNth t
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
                  (∑ v : Fin (2 * s + 4), A (J 5)
                    ((Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))))) v) *
                    (∑ w : Fin (2 * s + 3), A (J 6)
                      ((Fin.removeNth v
                        (Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I)))))) w) *
                      (normalEvenHermiteCoeff (s + 1) *
                        evenPairProductOfProjTwo (s := s + 1)
                          (A.transpose * A)
                          (oddSevenResidualIndex I p q r t u v w))))))))) =
      applyRectTensor A (oddSevenPathAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor oddSevenPathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 7 → Fin n) → (Fin (2 * s + 9) → Fin n) →
      Fin (2 * s + 9) → Fin (2 * s + 8) → Fin (2 * s + 7) →
        Fin (2 * s + 6) → Fin (2 * s + 5) → Fin (2 * s + 4) →
          Fin (2 * s + 3) → ℝ :=
    fun K I p q r t u v w =>
      (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (oddSevenResidualIndex I p q r t u v w) *
        (if oddSevenPathIndex I p q r t u v w = K then 1 else 0)) *
        ∏ j : Fin 7, A (J j) (K j)
  change _ = ∑ K : Fin 7 → Fin n, ∑ I, ∑ p, ∑ q, ∑ r, ∑ t, ∑ u, ∑ v, ∑ w,
    G K I p q r t u v w
  have hswap :
      (∑ K : Fin 7 → Fin n, ∑ I : Fin (2 * s + 9) → Fin n,
        ∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
          ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
            ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
              ∑ w : Fin (2 * s + 3), G K I p q r t u v w) =
        ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
              ∑ v : Fin (2 * s + 4), ∑ w : Fin (2 * s + 3),
                ∑ K : Fin 7 → Fin n, G K I p q r t u v w := by
    calc
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ K : Fin 7 → Fin n,
          ∑ p : Fin (2 * s + 9), ∑ q : Fin (2 * s + 8),
            ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
              ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ K : Fin 7 → Fin n, ∑ q : Fin (2 * s + 8),
            ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
              ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ K : Fin 7 → Fin n,
            ∑ r : Fin (2 * s + 7), ∑ t : Fin (2 * s + 6),
              ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ K : Fin 7 → Fin n, ∑ t : Fin (2 * s + 6),
              ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ t : Fin (2 * s + 6), ∑ K : Fin 7 → Fin n,
              ∑ u : Fin (2 * s + 5), ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
              ∑ K : Fin 7 → Fin n, ∑ v : Fin (2 * s + 4),
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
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
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
              ∑ v : Fin (2 * s + 4), ∑ K : Fin 7 → Fin n,
                ∑ w : Fin (2 * s + 3), G K I p q r t u v w := by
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
      _ = ∑ I : Fin (2 * s + 9) → Fin n, ∑ p : Fin (2 * s + 9),
          ∑ q : Fin (2 * s + 8), ∑ r : Fin (2 * s + 7),
            ∑ t : Fin (2 * s + 6), ∑ u : Fin (2 * s + 5),
              ∑ v : Fin (2 * s + 4), ∑ w : Fin (2 * s + 3),
                ∑ K : Fin 7 → Fin n, G K I p q r t u v w := by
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
  have hpath :
      ∑ K : Fin 7 → Fin n, G K I p q r t u v w =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (oddSevenResidualIndex I p q r t u v w)) *
          ∏ j : Fin 7, A (J j) (oddSevenPathIndex I p q r t u v w j) := by
    dsimp [G]
    calc
      _ = ∑ K : Fin 7 → Fin n,
          ((b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
                (oddSevenResidualIndex I p q r t u v w)) *
            (if oddSevenPathIndex I p q r t u v w = K then 1 else 0)) *
              ∏ j : Fin 7, A (J j) (K j) := by rfl
      _ = _ := by
        rw [Finset.sum_eq_single (oddSevenPathIndex I p q r t u v w)]
        · simp
        · intro K hK hne
          have hne' : oddSevenPathIndex I p q r t u v w ≠ K := by
            intro h
            exact hne h.symm
          simp [hne']
        · simp
  rw [hpath]
  have hpath0 : oddSevenPathIndex I p q r t u v w 0 = I p := by
    simp [oddSevenPathIndex]
  have hpath1 : oddSevenPathIndex I p q r t u v w 1 =
      (Fin.removeNth p I) q := by
    simp only [oddSevenPathIndex]
    rw [show (1 : Fin 7) = Fin.succ (0 : Fin 6) by rfl, Fin.cases_succ]
    rfl
  have hpath2 : oddSevenPathIndex I p q r t u v w 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    simp only [oddSevenPathIndex]
    rw [show (2 : Fin 7) = Fin.succ (1 : Fin 6) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 6) = Fin.succ (0 : Fin 5) by rfl, Fin.cases_succ]
    rfl
  have hpath3 : oddSevenPathIndex I p q r t u v w 3 =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    simp only [oddSevenPathIndex]
    rw [show (3 : Fin 7) = Fin.succ (2 : Fin 6) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl, Fin.cases_succ]
    rfl
  have hpath4 : oddSevenPathIndex I p q r t u v w 4 =
      (Fin.removeNth t
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    simp only [oddSevenPathIndex]
    rw [show (4 : Fin 7) = Fin.succ (3 : Fin 6) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 6) = Fin.succ (2 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl, Fin.cases_succ]
    rfl
  have hpath5 : oddSevenPathIndex I p q r t u v w 5 =
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    simp only [oddSevenPathIndex]
    rw [show (5 : Fin 7) = Fin.succ (4 : Fin 6) by rfl, Fin.cases_succ]
    rw [show (4 : Fin 6) = Fin.succ (3 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
    rfl
  have hpath6 : oddSevenPathIndex I p q r t u v w 6 =
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r
              (Fin.removeNth q (Fin.removeNth p I)))))) w := by
    simp only [oddSevenPathIndex]
    rw [show (6 : Fin 7) = Fin.succ (5 : Fin 6) by rfl, Fin.cases_succ]
    rw [show (5 : Fin 6) = Fin.succ (4 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (4 : Fin 5) = Fin.succ (3 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
  simp only [Fin.prod_univ_succ]
  rw [hpath0]
  have hpath1' : oddSevenPathIndex I p q r t u v w (Fin.succ (0 : Fin 6)) =
      (Fin.removeNth p I) q := by
    change oddSevenPathIndex I p q r t u v w (1 : Fin 7) = _
    exact hpath1
  rw [hpath1']
  have hpath2' :
      oddSevenPathIndex I p q r t u v w
          (Fin.succ (Fin.succ (0 : Fin 5))) =
        (Fin.removeNth q (Fin.removeNth p I)) r := by
    change oddSevenPathIndex I p q r t u v w (2 : Fin 7) = _
    exact hpath2
  rw [hpath2']
  have hpath3' :
      oddSevenPathIndex I p q r t u v w
          (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4)))) =
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    change oddSevenPathIndex I p q r t u v w (3 : Fin 7) = _
    exact hpath3
  rw [hpath3']
  have hpath4' :
      oddSevenPathIndex I p q r t u v w
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))))) =
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    change oddSevenPathIndex I p q r t u v w (4 : Fin 7) = _
    exact hpath4
  rw [hpath4']
  have hpath5' :
      oddSevenPathIndex I p q r t u v w
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))))) =
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    change oddSevenPathIndex I p q r t u v w (5 : Fin 7) = _
    exact hpath5
  rw [hpath5']
  have hpath6' :
      oddSevenPathIndex I p q r t u v w
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
            (Fin.succ (0 : Fin 1))))))) =
        (Fin.removeNth v
          (Fin.removeNth u
            (Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I)))))) w := by
    change oddSevenPathIndex I p q r t u v w (6 : Fin 7) = _
    exact hpath6
  rw [hpath6']
  simp only [Fin.prod_univ_zero]
  have hJ1 : J (Fin.succ (0 : Fin 6)) = J (1 : Fin 7) := by rfl
  have hJ2 : J (Fin.succ (Fin.succ (0 : Fin 5))) = J (2 : Fin 7) := by rfl
  have hJ3 :
      J (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4)))) = J (3 : Fin 7) := by rfl
  have hJ4 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))))) = J (4 : Fin 7) := by rfl
  have hJ5 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))))) =
        J (5 : Fin 7) := by rfl
  have hJ6 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ
        (Fin.succ (0 : Fin 1))))))) = J (6 : Fin 7) := by rfl
  rw [hJ1, hJ2, hJ3, hJ4, hJ5, hJ6]
  ring

/-- The finite form `(1 / 7!) ∑_K ((2s+9)!⁻¹ · (pm-projected seven-slot aggregate)_K)²`; at
`pm = Aᵀ A` it is the squared level-7 norm of the restricted source level
(`norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm`). -/
def oddSevenProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 9) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 7 : ℝ)⁻¹ *
    ∑ K : Fin 7 → Fin n,
      ((Nat.factorial (2 * s + 9) : ℝ)⁻¹ *
        applyTensor pm (oddSevenPathAggregate (s := s) b pm) K) ^ 2

lemma oddSevenProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 9) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    oddSevenProjectionForm b (projPerpMatrix θ) ≤
      (Nat.factorial 7 : ℝ)⁻¹ * (Nat.factorial (2 * s + 9) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 7 → Fin n,
          (oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (oddSevenPathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 9) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 7 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddSevenPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 7 → Fin n,
          (c * oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 7 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddSevenPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 7 → Fin n,
            ((applyTensor (projPerpMatrix θ)
              (oddSevenPathAggregate (s := s) b (projPerpMatrix θ))) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 7 → Fin n,
          (oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 7 → Fin n,
          (c * oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold oddSevenProjectionForm
  calc
    (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ K : Fin 7 → Fin n,
          ((Nat.factorial (2 * s + 9) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (oddSevenPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ K : Fin 7 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddSevenPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ K : Fin 7 → Fin n,
          (c * oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 7 : ℝ)⁻¹ *
        (Nat.factorial (2 * s + 9) : ℝ)⁻¹ ^ 2 *
          ∑ K : Fin 7 → Fin n,
            (oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (Nat.factorial 7 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 7 → Fin n,
              (oddSevenPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 9000000 in
lemma norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 7
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 9) f)))‖ ^ 2 =
      oddSevenProjectionForm (barycenter (2 * s + 9) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 9) → Fin n)
      (p : Fin (2 * s + 9)) (q : Fin (2 * s + 8))
      (r : Fin (2 * s + 7)) (t : Fin (2 * s + 6))
      (u : Fin (2 * s + 5)) (v : Fin (2 * s + 4))
      (w : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          ((Fin.removeNth w
            (Fin.removeNth v
              (Fin.removeNth u
                (Fin.removeNth t
                  (Fin.removeNth r
                    (Fin.removeNth q (Fin.removeNth p I))))))) j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (oddSevenResidualIndex I p q r t u v w) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (Fin.removeNth w
        (Fin.removeNth v
          (Fin.removeNth u
            (Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I)))))))
  simp_rw [hprod, ← hpm] at hgeneric
  have hcontract (J : Fin 7 → Fin m) :
      ∑ I : Fin (2 * s + 9) → Fin n, barycenter (2 * s + 9) f I *
          (∑ p : Fin (2 * s + 9), A (J 0) (I p) *
            (∑ q : Fin (2 * s + 8), A (J 1) ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 7), A (J 2)
                ((Fin.removeNth q (Fin.removeNth p I)) r) *
                (∑ t : Fin (2 * s + 6), A (J 3)
                  ((Fin.removeNth r
                    (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∑ u : Fin (2 * s + 5), A (J 4)
                    ((Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I)))) u) *
                    (∑ v : Fin (2 * s + 4), A (J 5)
                      ((Fin.removeNth u
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I))))) v) *
                      (∑ w : Fin (2 * s + 3), A (J 6)
                        ((Fin.removeNth v
                          (Fin.removeNth u
                            (Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q
                                  (Fin.removeNth p I)))))) w) *
                        (normalEvenHermiteCoeff (s + 1) *
                          evenPairProductOfProjTwo (s := s + 1)
                            (A.transpose * A)
                            (oddSevenResidualIndex I p q r t u v w))))))))) =
        applyRectTensor A
          (oddSevenPathAggregate (s := s)
            (barycenter (2 * s + 9) f) (A.transpose * A)) J := by
    exact oddSevenPathAggregate_applyRectTensor (s := s) A
      (barycenter (2 * s + 9) f) J
  simp_rw [hcontract] at hgeneric
  unfold oddSevenProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_oddSevenProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 9) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      oddSevenProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 7 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        oddSevenPathAggregate (s := s) b pm K) := by
    unfold oddSevenPathAggregate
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
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if oddSevenPathIndex I p q r t u v w = K then (1 : ℝ) else 0) :=
      measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (oddSevenResidualIndex I p q r t u v w))).mul hind
  unfold oddSevenProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (oddSevenPathAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 7, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- The frame average of the squared level-7 norm of the restricted level-`(2 * s + 9)` part of
`f` equals the sphere average of `oddSevenProjectionForm` at `I - θ θᵀ`. -/
theorem lintegral_levelProjL2_seven_odd_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 7
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 9) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * s + 9) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (oddSevenProjectionForm (barycenter (2 * s + 9) f) Pm)) :=
    (measurable_oddSevenProjectionForm (barycenter (2 * s + 9) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 7
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 9) f)))‖ ^ 2) =
        ENNReal.ofReal (oddSevenProjectionForm (barycenter (2 * s + 9) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 7
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 9) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * s + 9) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * s + 9) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma oddSevenSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := ((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
    (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
      normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 7 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 7 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddSevenSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (oddSevenSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddSevenSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 7 → Fin n,
        (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 7 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          oddSevenPathAggregate (s := t)
            (barycenter (2 * t + 9) f) pm K) := by
      unfold oddSevenPathAggregate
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
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if oddSevenPathIndex I p q r0 t0 u0 v0 w0 = K then (1 : ℝ) else 0) :=
        measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (oddSevenResidualIndex I p q r0 t0 u0 v0 w0))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 4000000 in
lemma lintegral_oddSevenProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * t + 9) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 7 : ℝ)⁻¹ *
          (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
                (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 9) f +
                (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 7 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 7 → Fin n,
      (oddSevenPathAggregate (s := t) (barycenter (2 * t + 9) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact oddSevenSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * t + 9) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact oddSevenProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 9) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (oddSevenProjectionForm (barycenter (2 * t + 9) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
              (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 9) f +
              (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact oddSevenSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 7 : ℝ)⁻¹ *
          (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
                (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 9) f +
                (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f)))) := rfl

/-- The constant in `lintegral_levelProjL2_seven_odd_frame_le`. -/
def oddSevenSphereLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 7 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
        (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 9) : ℝ) +
        (2 * (t : ℝ) + 7) ^ 2 * (Nat.factorial (2 * t + 7) : ℝ))

set_option maxHeartbeats 1500000 in
/-- Averaged over a uniform codimension-one frame law, the squared level-7 norm of the
restriction of the level-`(2 * t + 9)` Hermite part of a zero-homogeneous `L²` function `f` is at
most `oddSevenSphereLowerConst t / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_levelProjL2_seven_odd_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 7
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 9) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (oddSevenSphereLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_seven_odd_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_oddSevenProjectionForm_sphere_le hn f hf hhom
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
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 9) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 7) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 9) f +
          (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f ≤
        (2 * (Nat.factorial (2 * t + 9) : ℝ) +
          (2 * (t : ℝ) + 7) ^ 2 *
            (Nat.factorial (2 * t + 7) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 7) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 9) f +
          (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f ≤
          2 * ((Nat.factorial (2 * t + 9) : ℝ) * N) +
            (2 * (t : ℝ) + 7) ^ 2 *
              ((Nat.factorial (2 * t + 7) : ℝ) * N) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hA (by norm_num))
          (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 9) : ℝ) +
          (2 * (t : ℝ) + 7) ^ 2 *
            (Nat.factorial (2 * t + 7) : ℝ)) * N := by ring
  have hconst :
      (Nat.factorial 7 : ℝ)⁻¹ *
          (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
          (D⁻¹ *
            ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
                (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              ((2 * (Nat.factorial (2 * t + 9) : ℝ) +
                (2 * (t : ℝ) + 7) ^ 2 *
                  (Nat.factorial (2 * t + 7) : ℝ)) * N))) =
        oddSevenSphereLowerConst t / D * N := by
    dsimp [oddSevenSphereLowerConst]
    ring
  calc
    (Nat.factorial 7 : ℝ)⁻¹ *
      (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
        ((D⁻¹) *
          ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
              (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 9) f +
              (2 * (t : ℝ) + 7) ^ 2 * hsNormSqBarycenter (2 * t + 7) f))) ≤
      (Nat.factorial 7 : ℝ)⁻¹ *
        (Nat.factorial (2 * t + 9) : ℝ)⁻¹ ^ 2 *
        ((D⁻¹) *
          ((((2 * t + 9) * (2 * t + 8) * (2 * t + 7) * (2 * t + 6) *
              (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            ((2 * (Nat.factorial (2 * t + 9) : ℝ) +
              (2 * (t : ℝ) + 7) ^ 2 *
                (Nat.factorial (2 * t + 7) : ℝ)) * N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = oddSevenSphereLowerConst t / D * N := by
      dsimp [D]
      rw [hconst]
    _ = oddSevenSphereLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
      rw [hD, hN]

end
end UniqueGames.EldanMoshkovitz
