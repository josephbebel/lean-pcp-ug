import UniqueGames.EldanMoshkovitz.EvenSource.CarrierReindex
import UniqueGames.EldanMoshkovitz.EvenSource.SixContraction
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Target level six, source degree `2*s+8`: the sphere estimate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093).  The target-level-six coefficient tensor
`evenSixTargetAggregate` (from `UniqueGames.EldanMoshkovitz.EvenSource.CarrierReindex`) is first
transported to a canonical path with the six target indices in front
(`evenSixTargetAggregate_barycenter_eq_canonical`).  The residual pair product and the barycenter
are kept until the residual `(i,j)` quadratic form is formed.  The frame average is then written
as a sphere average (`lintegral_levelProjL2_six_even_frame_eq_sphere`) and bounded with the same
fourth-moment and repeated-pair trace step as the lower target levels; the six target coordinates
are part of the index `K`, not sphere variables.  The result is
`lintegral_levelProjL2_six_even_frame_le`.
-/

/-- The embedding of the residual slots as the last `2*s+2` slots of `Fin (2*s+8)`. -/
def evenSixTailSlotGeneral {s : ℕ} : Fin (2 * s + 2) → Fin (2 * s + 8) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 6 j)

/-- The slot permutation sending the contracted slots `p, q, r, t, u, v` to `0, …, 5` and the
residual slots to the tail; `evenSixTargetInsertedPath` is `evenSixCanonicalPath` composed with
it. -/
def evenSixTransportSlotGeneral {s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) :
    Fin (2 * s + 8) → Fin (2 * s + 8) :=
  @Fin.insertNth (2 * s + 7)
      (fun _ : Fin (2 * s + 8) => Fin (2 * s + 8)) p
      (0 : Fin (2 * s + 8))
    (@Fin.insertNth (2 * s + 6)
      (fun _ : Fin (2 * s + 7) => Fin (2 * s + 8)) q
      (1 : Fin (2 * s + 8))
      (@Fin.insertNth (2 * s + 5)
        (fun _ : Fin (2 * s + 6) => Fin (2 * s + 8)) r
        (2 : Fin (2 * s + 8))
        (@Fin.insertNth (2 * s + 4)
          (fun _ : Fin (2 * s + 5) => Fin (2 * s + 8)) t
          (3 : Fin (2 * s + 8))
          (@Fin.insertNth (2 * s + 3)
            (fun _ : Fin (2 * s + 4) => Fin (2 * s + 8)) u
            (4 : Fin (2 * s + 8))
            (@Fin.insertNth (2 * s + 2)
              (fun _ : Fin (2 * s + 3) => Fin (2 * s + 8)) v
              (5 : Fin (2 * s + 8))
              (evenSixTailSlotGeneral (s := s)))))))

/-- The canonical inserted path: the six target indices `K 0, …, K 5` in front, followed by
`R`. -/
def evenSixCanonicalPath {n s : ℕ} (K : Fin 6 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 8) → Fin n :=
  (0 : Fin (2 * s + 8)).insertNth (K 0)
    ((0 : Fin (2 * s + 7)).insertNth (K 1)
      ((0 : Fin (2 * s + 6)).insertNth (K 2)
        ((0 : Fin (2 * s + 5)).insertNth (K 3)
          ((0 : Fin (2 * s + 4)).insertNth (K 4)
            ((0 : Fin (2 * s + 3)).insertNth (K 5) R)))))

lemma evenSixTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) :
    Function.Injective (evenSixTransportSlotGeneral p q r t u v) := by
  have htail : Function.Injective (evenSixTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [evenSixTailSlotGeneral] using hv
  have htail_gt (j : Fin (2 * s + 2)) :
      5 < (evenSixTailSlotGeneral (s := s) j).val := by
    simp [evenSixTailSlotGeneral, Fin.natAdd]
    omega
  have hval5 : ((5 : Fin (2 * s + 8)).val) = 5 := by
    change 5 % (2 * s + 8) = 5
    exact Nat.mod_eq_of_lt (by omega)
  have hval4 : ((4 : Fin (2 * s + 8)).val) = 4 := by
    change 4 % (2 * s + 8) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hval3 : ((3 : Fin (2 * s + 8)).val) = 3 := by
    change 3 % (2 * s + 8) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hval2 : ((2 : Fin (2 * s + 8)).val) = 2 := by
    change 2 % (2 * s + 8) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hval1 : ((1 : Fin (2 * s + 8)).val) = 1 := by
    change 1 % (2 * s + 8) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval0 : ((0 : Fin (2 * s + 8)).val) = 0 := by
    change 0 % (2 * s + 8) = 0
    simp
  have htail_ne_5 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (5 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval5] at hv
    omega
  have htail_ne_4 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (4 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval4] at hv
    omega
  have htail_ne_3 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (3 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval3] at hv
    omega
  have htail_ne_2 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (2 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval2] at hv
    omega
  have htail_ne_1 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (1 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval1] at hv
    omega
  have htail_ne_0 (a : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) a ≠ (0 : Fin (2 * s + 8)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt a
    rw [hval0] at hv
    omega
  have fin_ne_of_val_ne {a b : Fin (2 * s + 8)}
      (hval : a.val ≠ b.val) : a ≠ b := by
    intro h
    exact hval (congrArg Fin.val h)
  have h54 := fin_ne_of_val_ne (a := (5 : Fin (2 * s + 8)))
    (b := (4 : Fin (2 * s + 8))) (by rw [hval5, hval4]; omega)
  have h53 := fin_ne_of_val_ne (a := (5 : Fin (2 * s + 8)))
    (b := (3 : Fin (2 * s + 8))) (by rw [hval5, hval3]; omega)
  have h52 := fin_ne_of_val_ne (a := (5 : Fin (2 * s + 8)))
    (b := (2 : Fin (2 * s + 8))) (by rw [hval5, hval2]; omega)
  have h51 := fin_ne_of_val_ne (a := (5 : Fin (2 * s + 8)))
    (b := (1 : Fin (2 * s + 8))) (by rw [hval5, hval1]; omega)
  have h50 := fin_ne_of_val_ne (a := (5 : Fin (2 * s + 8)))
    (b := (0 : Fin (2 * s + 8))) (by rw [hval5, hval0]; omega)
  have h43 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 8)))
    (b := (3 : Fin (2 * s + 8))) (by rw [hval4, hval3]; omega)
  have h42 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 8)))
    (b := (2 : Fin (2 * s + 8))) (by rw [hval4, hval2]; omega)
  have h41 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 8)))
    (b := (1 : Fin (2 * s + 8))) (by rw [hval4, hval1]; omega)
  have h40 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 8)))
    (b := (0 : Fin (2 * s + 8))) (by rw [hval4, hval0]; omega)
  have h32 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 8)))
    (b := (2 : Fin (2 * s + 8))) (by rw [hval3, hval2]; omega)
  have h31 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 8)))
    (b := (1 : Fin (2 * s + 8))) (by rw [hval3, hval1]; omega)
  have h30 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 8)))
    (b := (0 : Fin (2 * s + 8))) (by rw [hval3, hval0]; omega)
  have h21 := fin_ne_of_val_ne (a := (2 : Fin (2 * s + 8)))
    (b := (1 : Fin (2 * s + 8))) (by rw [hval2, hval1]; omega)
  have h20 := fin_ne_of_val_ne (a := (2 : Fin (2 * s + 8)))
    (b := (0 : Fin (2 * s + 8))) (by rw [hval2, hval0]; omega)
  have h10 := fin_ne_of_val_ne (a := (1 : Fin (2 * s + 8)))
    (b := (0 : Fin (2 * s + 8))) (by rw [hval1, hval0]; omega)
  have insert_ne {n : ℕ} (p0 : Fin (n + 1))
      (x y : Fin (2 * s + 8)) (g : Fin n → Fin (2 * s + 8))
      (hxy : x ≠ y) (hg : ∀ i, g i ≠ y) (j : Fin (n + 1)) :
      @Fin.insertNth n (fun _ : Fin (n + 1) => Fin (2 * s + 8)) p0 x g j ≠ y := by
    exact insertNth_ne_of_ne_of_ne p0 x y g hxy hg j
  let S5 : Fin (2 * s + 3) → Fin (2 * s + 8) :=
    @Fin.insertNth (2 * s + 2)
      (fun _ : Fin (2 * s + 3) => Fin (2 * s + 8)) v
      (5 : Fin (2 * s + 8)) (evenSixTailSlotGeneral (s := s))
  have hS5 : Function.Injective S5 := by
    dsimp [S5]
    exact insertNth_injective_of_injective v 5
      (evenSixTailSlotGeneral (s := s)) htail htail_ne_5
  have hS5_ne_four : ∀ j, S5 j ≠ (4 : Fin (2 * s + 8)) := by
    intro j
    simpa [S5] using insert_ne v 5 4 (evenSixTailSlotGeneral (s := s)) h54
      htail_ne_4 j
  have hS5_ne_three : ∀ j, S5 j ≠ (3 : Fin (2 * s + 8)) := by
    intro j
    simpa [S5] using insert_ne v 5 3 (evenSixTailSlotGeneral (s := s)) h53
      htail_ne_3 j
  have hS5_ne_two : ∀ j, S5 j ≠ (2 : Fin (2 * s + 8)) := by
    intro j
    simpa [S5] using insert_ne v 5 2 (evenSixTailSlotGeneral (s := s)) h52
      htail_ne_2 j
  have hS5_ne_one : ∀ j, S5 j ≠ (1 : Fin (2 * s + 8)) := by
    intro j
    simpa [S5] using insert_ne v 5 1 (evenSixTailSlotGeneral (s := s)) h51
      htail_ne_1 j
  have hS5_ne_zero : ∀ j, S5 j ≠ (0 : Fin (2 * s + 8)) := by
    intro j
    simpa [S5] using insert_ne v 5 0 (evenSixTailSlotGeneral (s := s)) h50
      htail_ne_0 j
  let S4 : Fin (2 * s + 4) → Fin (2 * s + 8) :=
    @Fin.insertNth (2 * s + 3)
      (fun _ : Fin (2 * s + 4) => Fin (2 * s + 8)) u
      (4 : Fin (2 * s + 8)) S5
  have hS4 : Function.Injective S4 := by
    dsimp [S4]
    exact insertNth_injective_of_injective u 4 S5 hS5 hS5_ne_four
  have hS4_ne_three : ∀ j, S4 j ≠ (3 : Fin (2 * s + 8)) := by
    intro j
    simpa [S4] using insert_ne u 4 3 S5 h43 hS5_ne_three j
  have hS4_ne_two : ∀ j, S4 j ≠ (2 : Fin (2 * s + 8)) := by
    intro j
    simpa [S4] using insert_ne u 4 2 S5 h42 hS5_ne_two j
  have hS4_ne_one : ∀ j, S4 j ≠ (1 : Fin (2 * s + 8)) := by
    intro j
    simpa [S4] using insert_ne u 4 1 S5 h41 hS5_ne_one j
  have hS4_ne_zero : ∀ j, S4 j ≠ (0 : Fin (2 * s + 8)) := by
    intro j
    simpa [S4] using insert_ne u 4 0 S5 h40 hS5_ne_zero j
  let S3 : Fin (2 * s + 5) → Fin (2 * s + 8) :=
    @Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 8)) t
      (3 : Fin (2 * s + 8)) S4
  have hS3 : Function.Injective S3 := by
    dsimp [S3]
    exact insertNth_injective_of_injective t 3 S4 hS4 hS4_ne_three
  have hS3_ne_two : ∀ j, S3 j ≠ (2 : Fin (2 * s + 8)) := by
    intro j
    simpa [S3] using insert_ne t 3 2 S4 h32 hS4_ne_two j
  have hS3_ne_one : ∀ j, S3 j ≠ (1 : Fin (2 * s + 8)) := by
    intro j
    simpa [S3] using insert_ne t 3 1 S4 h31 hS4_ne_one j
  have hS3_ne_zero : ∀ j, S3 j ≠ (0 : Fin (2 * s + 8)) := by
    intro j
    simpa [S3] using insert_ne t 3 0 S4 h30 hS4_ne_zero j
  let S2 : Fin (2 * s + 6) → Fin (2 * s + 8) :=
    @Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 8)) r
      (2 : Fin (2 * s + 8)) S3
  have hS2 : Function.Injective S2 := by
    dsimp [S2]
    exact insertNth_injective_of_injective r 2 S3 hS3 hS3_ne_two
  have hS2_ne_one : ∀ j, S2 j ≠ (1 : Fin (2 * s + 8)) := by
    intro j
    simpa [S2] using insert_ne r 2 1 S3 h21 hS3_ne_one j
  have hS2_ne_zero : ∀ j, S2 j ≠ (0 : Fin (2 * s + 8)) := by
    intro j
    simpa [S2] using insert_ne r 2 0 S3 h20 hS3_ne_zero j
  let S1 : Fin (2 * s + 7) → Fin (2 * s + 8) :=
    @Fin.insertNth (2 * s + 6)
      (fun _ : Fin (2 * s + 7) => Fin (2 * s + 8)) q
      (1 : Fin (2 * s + 8)) S2
  have hS1 : Function.Injective S1 := by
    dsimp [S1]
    exact insertNth_injective_of_injective q 1 S2 hS2 hS2_ne_one
  have hS1_ne_zero : ∀ j, S1 j ≠ (0 : Fin (2 * s + 8)) := by
    intro j
    simpa [S1] using insert_ne q 1 0 S2 h10 hS2_ne_zero j
  have hfinal : Function.Injective
      (@Fin.insertNth (2 * s + 7)
        (fun _ : Fin (2 * s + 8) => Fin (2 * s + 8)) p
        (0 : Fin (2 * s + 8)) S1) :=
    insertNth_injective_of_injective p 0 S1 hS1 hS1_ne_zero
  simpa [evenSixTransportSlotGeneral, S1, S2, S3, S4, S5] using hfinal

lemma evenSixTargetInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) (K : Fin 6 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    evenSixTargetInsertedPath p q r t u v K R =
      evenSixCanonicalPath K R ∘ evenSixTransportSlotGeneral p q r t u v := by
  let S : Fin (2 * s + 8) → Fin n := evenSixCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, evenSixCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, evenSixCanonicalPath]
  have h2 : S 2 = K 2 := by simp [S, evenSixCanonicalPath]; rfl
  have h3 : S 3 = K 3 := by simp [S, evenSixCanonicalPath]; rfl
  have h4 : S 4 = K 4 := by simp [S, evenSixCanonicalPath]; rfl
  have h5 : S 5 = K 5 := by simp [S, evenSixCanonicalPath]; rfl
  have htail_index (j : Fin (2 * s + 2)) :
      evenSixTailSlotGeneral (s := s) j =
        Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ j))))) := by
    apply Fin.ext
    simp [evenSixTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ evenSixTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, evenSixCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
      (u.insertNth 4 (v.insertNth 5 (evenSixTailSlotGeneral (s := s)))))))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (r.insertNth 2 (t.insertNth 3
      (u.insertNth 4 (v.insertNth 5 (evenSixTailSlotGeneral (s := s))))))
  have hcomp3 := evenTwo_comp_insertNth S r 2
    (t.insertNth 3 (u.insertNth 4
      (v.insertNth 5 (evenSixTailSlotGeneral (s := s)))))
  have hcomp4 := evenTwo_comp_insertNth S t 3
    (u.insertNth 4 (v.insertNth 5 (evenSixTailSlotGeneral (s := s))))
  have hcomp5 := evenTwo_comp_insertNth S u 4
    (v.insertNth 5 (evenSixTailSlotGeneral (s := s)))
  have hcomp6 := evenTwo_comp_insertNth S v 5
    (evenSixTailSlotGeneral (s := s))
  calc
    evenSixTargetInsertedPath p q r t u v K R =
        p.insertNth (S 0)
          (q.insertNth (S 1)
            (r.insertNth (S 2)
              (t.insertNth (S 3)
                (u.insertNth (S 4)
                  (v.insertNth (S 5)
                    (S ∘ evenSixTailSlotGeneral (s := s))))))) := by
      simp [evenSixTargetInsertedPath, h0, h1, h2, h3, h4, h5, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2 (t.insertNth 3
          (u.insertNth 4 (v.insertNth 5
            (evenSixTailSlotGeneral (s := s))))))) := by
      rw [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5, hcomp6]
    _ = evenSixCanonicalPath K R ∘
        evenSixTransportSlotGeneral p q r t u v := by rfl

lemma barycenter_evenSixTargetInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
    (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
    (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) (K : Fin 6 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 8) f (evenSixTargetInsertedPath p q r t u v K R) =
      barycenter (2 * s + 8) f (evenSixCanonicalPath K R) := by
  rw [evenSixTargetInsertedPath_eq_canonical_comp]
  simpa [evenSixTransportSlotGeneral,
    evenSixTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (evenSixTransportSlotGeneral p q r t u v)
        (Finite.injective_iff_bijective.1
          (evenSixTransportSlotGeneral_injective p q r t u v)))
      f (evenSixCanonicalPath K R))

lemma evenSixTargetAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 6 → Fin n) :
    evenSixTargetAggregate (barycenter (2 * s + 8) f) pm K =
      ((2 * s + 8) * (2 * s + 7) * (2 * s + 6) * (2 * s + 5) *
          (2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 8) f (evenSixCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [evenSixTargetAggregate_eq_inserted]
  simp_rw [barycenter_evenSixTargetInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 8) f (evenSixCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
      ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
        ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
          ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 8) * (2 * s + 7) * (2 * s + 6) * (2 * s + 5) *
        (2 * s + 4) * (2 * s + 3) : ℝ) * ∑ R, F R
  calc
    (∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
            ∑ R : Fin (2 * s + 2) → Fin n, F R) =
      ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ R : Fin (2 * s + 2) → Fin n,
            ∑ v : Fin (2 * s + 3), F R := by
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
    _ = ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ u : Fin (2 * s + 4), ∑ R : Fin (2 * s + 2) → Fin n,
            ∑ v : Fin (2 * s + 3), F R := rfl
    _ = ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
          ∑ R : Fin (2 * s + 2) → Fin n,
            ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro r hr
              apply Finset.sum_congr rfl
              intro t ht
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ r : Fin (2 * s + 6), ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
            ∑ v : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro r hr
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
        ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
            ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 8),
        ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
              ∑ v : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_comm]
    _ = ∑ R : Fin (2 * s + 2) → Fin n,
        ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
          ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
            ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3), F R := by
              rw [Finset.sum_comm]
    _ = ((2 * s + 8) * (2 * s + 7) * (2 * s + 6) * (2 * s + 5) *
        (2 * s + 4) * (2 * s + 3) : ℝ) * ∑ R, F R := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul]
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              push_cast
              ring

/-- The source tuple `(K 0, …, K 5, i, j, U)`: the six target indices, the free pair `(i, j)` of
the residual quadratic form, and the remaining residual tuple `U`. -/
def evenSixSpherePath {n t : ℕ} (K : Fin 6 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 8) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2) (Fin.cons (K 3)
    (Fin.cons (K 4) (Fin.cons (K 5) (Fin.cons i (Fin.cons j U)))))))

/-- The `(i, j)` slice of the barycenter `b_{2t+8}(f)` at target path `K` and residual tuple `U`. -/
def evenSixSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 8) f (evenSixSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ)/2` of `evenSixSphereSliceMatrix`. -/
def evenSixSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (evenSixSphereSliceMatrix f K U i j +
      evenSixSphereSliceMatrix f K U j i) / 2

lemma evenSixSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 6 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (evenSixSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [evenSixSphereSymSliceMatrix]
  ring

lemma evenSixSpherePath_eq_canonical {n t : ℕ} (K : Fin 6 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    evenSixCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      evenSixSpherePath K i j U := by
  simp [evenSixCanonicalPath, evenSixSpherePath, Fin.insertNth_zero']

lemma evenSixSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 6 → Fin n) :
    evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
        (projPerpMatrix θ) K =
      ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
          (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenSixSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := evenSixTargetAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  rw [hcollapse]
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 8) f (evenSixCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
      (2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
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
            evenSixSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      evenSixSphereSliceMatrix f K U i j * θ i * θ j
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
      rw [evenSixSpherePath_eq_canonical]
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
      simp [evenSixSphereSliceMatrix]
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
    ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
        (2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
        (2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenSixSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
        (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenSixSphereSliceMatrix f K U i j * θ i * θ j) := by
      ring

lemma evenSixSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 6 → Fin n) :
    (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
          (2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [evenSixSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenSixSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenFourSphere_sum_quadratic_sym]
    simp [evenSixSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        evenSixSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenFourSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

set_option maxHeartbeats 4000000 in
lemma evenSixSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenSixSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 8) f := by
  classical
  let F : (Fin 6 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (evenSixSphereSliceMatrix f K U i j) ^ 2
  have hK1 :
      (∑ K : Fin 6 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ K5 : Fin 5 → Fin n, F (Fin.cons k0 K5) := by
    simpa using (sum_cons_index (k := 5) (n := n) F)
  have hK2 (k0 : Fin n) :
      (∑ K5 : Fin 5 → Fin n, F (Fin.cons k0 K5)) =
        ∑ k1 : Fin n, ∑ K4 : Fin 4 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 K4)) := by
    simpa using (sum_cons_index (k := 4) (n := n)
      (fun K5 : Fin 5 → Fin n => F (Fin.cons k0 K5)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K4 : Fin 4 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 K4))) =
        ∑ k2 : Fin n, ∑ K3 : Fin 3 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3))) := by
    simpa using (sum_cons_index (k := 3) (n := n)
      (fun K4 : Fin 4 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 K4))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K3 : Fin 3 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3)))) =
        ∑ k3 : Fin n, ∑ K2 : Fin 2 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K2)))) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3)))))
  have hK5 (k0 k1 k2 k3 : Fin n) :
      (∑ K2 : Fin 2 → Fin n,
        F (Fin.cons k0 (Fin.cons k1
          (Fin.cons k2 (Fin.cons k3 K2))))) =
        ∑ k4 : Fin n, ∑ K1 : Fin 1 → Fin n,
          F (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 K1))))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1
          (Fin.cons k2 (Fin.cons k3 K2))))))
  have hK6 (k0 k1 k2 k3 k4 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        F (Fin.cons k0 (Fin.cons k1
          (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 K1)))))) =
        ∑ k5 : Fin n, ∑ K0 : Fin 0 → Fin n,
          F (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 K0)))))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1
          (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 K1)))))))
  have hnormal :
      hsNormSqBarycenter (2 * t + 8) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              (barycenter (2 * t + 8) f
                (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                  (Fin.cons k4 (Fin.cons k5
                    (Fin.cons i (Fin.cons j U))))))))) ^ 2 := by
    let B : (Fin (2 * t + 8) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 8) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 8) → Fin n, B I) =
          ∑ k0 : Fin n, ∑ I7 : Fin (2 * t + 7) → Fin n,
            B (Fin.cons k0 I7) := by
      simpa using (sum_cons_index (k := 2 * t + 7) (n := n) B)
    have h2 (k0 : Fin n) :
        (∑ I7 : Fin (2 * t + 7) → Fin n, B (Fin.cons k0 I7)) =
          ∑ k1 : Fin n, ∑ I6 : Fin (2 * t + 6) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 I6)) := by
      simpa using (sum_cons_index (k := 2 * t + 6) (n := n)
        (fun I7 : Fin (2 * t + 7) → Fin n => B (Fin.cons k0 I7)))
    have h3 (k0 k1 : Fin n) :
        (∑ I6 : Fin (2 * t + 6) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 I6))) =
          ∑ k2 : Fin n, ∑ I5 : Fin (2 * t + 5) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I5))) := by
      simpa using (sum_cons_index (k := 2 * t + 5) (n := n)
        (fun I6 : Fin (2 * t + 6) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 I6))))
    have h4 (k0 k1 k2 : Fin n) :
        (∑ I5 : Fin (2 * t + 5) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I5)))) =
          ∑ k3 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3 I4)))) := by
      simpa using (sum_cons_index (k := 2 * t + 4) (n := n)
        (fun I5 : Fin (2 * t + 5) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I5)))))
    have h5 (k0 k1 k2 k3 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 I4))))) =
          ∑ k4 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 I3))))) := by
      simpa using (sum_cons_index (k := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 I4))))))
    have h6 (k0 k1 k2 k3 k4 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 I3)))))) =
          ∑ k5 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 I2)))))) := by
      simpa using (sum_cons_index (k := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (Fin.cons k4 I3)))))))
    have h7 (k0 k1 k2 k3 k4 k5 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 I2))))))) =
          ∑ i : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5 (Fin.cons i I1))))))) := by
      simpa using (sum_cons_index (k := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 I2))))))))
    have h8 (k0 k1 k2 k3 k4 k5 i : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 (Fin.cons i I1)))))))) =
          ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5
                  (Fin.cons i (Fin.cons j U)))))))) := by
      simpa using (sum_cons_index (k := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 (Fin.cons i I1)))))))))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5, h6, h7, h8]
    rfl
  change (∑ K : Fin 6 → Fin n, F K) = _
  rw [hK1]
  simp_rw [hK2, hK3, hK4, hK5, hK6]
  simp only [F]
  simp
  change
    (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
      ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ U : Fin (2 * t) → Fin n,
        ∑ i : Fin n, ∑ j : Fin n,
          (evenSixSphereSliceMatrix f
            (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (Fin.cons k5 (default : Fin 0 → Fin n)))))))
            U i j) ^ 2) = _
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 8) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5
                  (Fin.cons i (Fin.cons j U))))))))) ^ 2) =
      ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ U : Fin (2 * t) → Fin n,
          ∑ i : Fin n, ∑ j : Fin n,
            (barycenter (2 * t + 8) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                (Fin.cons k4 (Fin.cons k5
                  (Fin.cons i (Fin.cons j U))))))))) ^ 2 := by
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
    exact evenFourSphere_sum_comm₃
      (fun i j U =>
        (barycenter (2 * t + 8) f
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
            (Fin.cons k4 (Fin.cons k5
              (Fin.cons i (Fin.cons j U))))))))) ^ 2)
  simp only [evenSixSphereSliceMatrix, evenSixSpherePath]
  exact horder.symm.trans hnormal.symm

lemma evenSixSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenSixSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 8) f := by
  classical
  rw [← evenSixSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (evenSixSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((evenSixSphereSliceMatrix f K U i j) ^ 2 +
          (evenSixSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [evenSixSphereSymSliceMatrix]
    nlinarith [sq_nonneg (evenSixSphereSliceMatrix f K U i j -
      evenSixSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((evenSixSphereSliceMatrix f K U i j) ^ 2 +
          (evenSixSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (evenSixSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (evenSixSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (evenSixSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((evenSixSphereSliceMatrix f K U i j) ^ 2 +
            (evenSixSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (evenSixSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (evenSixSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((evenSixSphereSliceMatrix f K U i j) ^ 2 +
            (evenSixSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (evenSixSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

lemma evenSixSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 6 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 6) *
        barycenter (2 * t + 6) f
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5)) := by
  have hdiag : ∀ i : Fin n,
      evenSixSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 8) f (evenSixSpherePath K i i U) := by
    intro i
    dsimp [evenSixSphereSymSliceMatrix, evenSixSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 7) → Fin n) :
      barycenter (2 * t + 8) f (Fin.cons a R) =
        barycenter (2 * t + 8) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 7) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 8) f (evenSixSpherePath K i i U) =
        barycenter (2 * t + 8) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5)))) := by
    dsimp [evenSixSpherePath]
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
  simp_rw [hdiag, hrot]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 6) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5))
  rw [htrace]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma evenSixSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f := by
  classical
  have hmass :
      hsNormSqBarycenter (2 * t + 6) f =
        ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
          ∑ k1 : Fin n, ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 6) f
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc U k0) k1) k2) k3) k4) k5)) ^ 2 := by
    let B : (Fin (2 * t + 6) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 6) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 6) → Fin n, B I) =
          ∑ k5 : Fin n, ∑ I5 : Fin (2 * t + 5) → Fin n,
            B (Fin.snoc I5 k5) := by
      simpa using (sum_snoc_index (K := 2 * t + 5) (n := n) B)
    have h2 (k5 : Fin n) :
        (∑ I5 : Fin (2 * t + 5) → Fin n, B (Fin.snoc I5 k5)) =
          ∑ k4 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.snoc (Fin.snoc I4 k4) k5) := by
      simpa using (sum_snoc_index (K := 2 * t + 4) (n := n)
        (fun I5 : Fin (2 * t + 5) → Fin n => B (Fin.snoc I5 k5)))
    have h3 (k5 k4 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n,
          B (Fin.snoc (Fin.snoc I4 k4) k5)) =
          ∑ k3 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc I3 k3) k4) k5) := by
      simpa using (sum_snoc_index (K := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n =>
          B (Fin.snoc (Fin.snoc I4 k4) k5)))
    have h4 (k5 k4 k3 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc I3 k3) k4) k5)) =
          ∑ k2 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4) k5) := by
      simpa using (sum_snoc_index (K := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc I3 k3) k4) k5)))
    have h5 (k5 k4 k3 k2 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4) k5)) =
          ∑ k1 : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1)
              k2) k3) k4) k5) := by
      simpa using (sum_snoc_index (K := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4) k5)))
    have h6 (k5 k4 k3 k2 k1 : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1)
            k2) k3) k4) k5)) =
          ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc U k0) k1) k2) k3) k4) k5) := by
      simpa using (sum_snoc_index (K := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1)
            k2) k3) k4) k5)))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5, h6]
    rfl
  simp_rw [evenSixSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq]
  let c : ℝ := 2 * (t : ℝ) + 6
  let G : (Fin 6 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n,
      (c * barycenter (2 * t + 6) f
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) (K 4)) (K 5))) ^ 2
  have hK1 :
      (∑ K : Fin 6 → Fin n, G K) =
        ∑ k0 : Fin n, ∑ K5 : Fin 5 → Fin n, G (Fin.cons k0 K5) := by
    simpa using (sum_cons_index (k := 5) (n := n) G)
  have hK2 (k0 : Fin n) :
      (∑ K5 : Fin 5 → Fin n, G (Fin.cons k0 K5)) =
        ∑ k1 : Fin n, ∑ K4 : Fin 4 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 K4)) := by
    simpa using (sum_cons_index (k := 4) (n := n)
      (fun K5 : Fin 5 → Fin n => G (Fin.cons k0 K5)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K4 : Fin 4 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 K4))) =
        ∑ k2 : Fin n, ∑ K3 : Fin 3 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3))) := by
    simpa using (sum_cons_index (k := 3) (n := n)
      (fun K4 : Fin 4 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 K4))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K3 : Fin 3 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3)))) =
        ∑ k3 : Fin n, ∑ K2 : Fin 2 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K2)))) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K3)))))
  have hK5 (k0 k1 k2 k3 : Fin n) :
      (∑ K2 : Fin 2 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K2))))) =
        ∑ k4 : Fin n, ∑ K1 : Fin 1 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 K1))))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K2))))))
  have hK6 (k0 k1 k2 k3 k4 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
          (Fin.cons k3 (Fin.cons k4 K1)))))) =
        ∑ k5 : Fin n, ∑ K0 : Fin 0 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 (Fin.cons k5 K0)))))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
          (Fin.cons k3 (Fin.cons k4 K1)))))))
  have hcoord0 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 0 = x0 := by rfl
  have hcoord1 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 1 = x1 := by rfl
  have hcoord2 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 2 = x2 := by rfl
  have hcoord3 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 3 = x3 := by rfl
  have hcoord4 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 4 = x4 := by rfl
  have hcoord5 (x0 x1 x2 x3 x4 x5 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 (Fin.cons x5 K0))))) : Fin 6 → Fin n) 5 = x5 := by rfl
  change (∑ K : Fin 6 → Fin n, G K) =
    (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f
  rw [hK1]
  simp_rw [hK2, hK3, hK4, hK5, hK6]
  simp only [G]
  simp only [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4, hcoord5]
  simp
  let H : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n →
      (Fin (2 * t) → Fin n) → ℝ := fun k0 k1 k2 k3 k4 k5 U =>
    (c * barycenter (2 * t + 6) f
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc U k0) k1) k2) k3) k4) k5)) ^ 2
  change
    (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
      ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ U : Fin (2 * t) → Fin n,
        H k0 k1 k2 k3 k4 k5 U) = c ^ 2 * hsNormSqBarycenter (2 * t + 6) f
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ U : Fin (2 * t) → Fin n,
          H k0 k1 k2 k3 k4 k5 U) =
      ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
        ∑ k1 : Fin n, ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
          H k0 k1 k2 k3 k4 k5 U := by
    calc
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ k5 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            H k0 k1 k2 k3 k4 k5 U) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              apply Finset.sum_congr rfl
              intro k2 hk2
              apply Finset.sum_congr rfl
              intro k3 hk3
              rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
          ∑ k5 : Fin n, ∑ k3 : Fin n, ∑ k4 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              apply Finset.sum_congr rfl
              intro k2 hk2
              rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k5 : Fin n,
          ∑ k2 : Fin n, ∑ k3 : Fin n, ∑ k4 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k5 : Fin n, ∑ k1 : Fin n,
          ∑ k2 : Fin n, ∑ k3 : Fin n, ∑ k4 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k0 hk0
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
          ∑ k2 : Fin n, ∑ k3 : Fin n, ∑ k4 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
          ∑ k2 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              apply Finset.sum_congr rfl
              intro k2 hk2
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
          ∑ k4 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k0 : Fin n, ∑ k4 : Fin n,
          ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k0 hk0
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k0 : Fin n,
          ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k0 : Fin n,
          ∑ k1 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              apply Finset.sum_congr rfl
              intro k0 hk0
              apply Finset.sum_congr rfl
              intro k1 hk1
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k0 : Fin n,
          ∑ k3 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              apply Finset.sum_congr rfl
              intro k0 hk0
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k0 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              apply Finset.sum_congr rfl
              intro k3 hk3
              apply Finset.sum_congr rfl
              intro k0 hk0
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k2 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              apply Finset.sum_congr rfl
              intro k3 hk3
              rw [Finset.sum_comm]
      _ = ∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
          ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n, H k0 k1 k2 k3 k4 k5 U := by
              apply Finset.sum_congr rfl
              intro k5 hk5
              apply Finset.sum_congr rfl
              intro k4 hk4
              apply Finset.sum_congr rfl
              intro k3 hk3
              apply Finset.sum_congr rfl
              intro k2 hk2
              rw [Finset.sum_comm]
  rw [horder]
  simp only [H, mul_pow]
  calc
    _ = c ^ 2 *
        (∑ k5 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
          ∑ k1 : Fin n, ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 6) f
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc U k0) k1) k2) k3) k4) k5)) ^ 2) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [← hmass]

set_option maxHeartbeats 4000000 in
lemma evenSixSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
              (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 8) f +
            (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ :=
    ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
      (2 * t + 4) * (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenSixSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using (evenSixSphereAggregate_sq_le f θ hθ K))
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        ∑ K : Fin 6 → Fin n,
          (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
            (projPerpMatrix θ) K) ^ 2) := by
      have heven (I : Fin (2 * t + 2) → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenPairProductOfProjTwo (s := t + 1) pm I) := by
        unfold evenPairProductOfProjTwo evenPairProductOfProj
        apply Finset.measurable_prod
        intro q hq
        exact measurable_const.sub (measurable_matrix_entry _ _)
      have hagg (K : Fin 6 → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f) pm K) := by
        unfold evenSixTargetAggregate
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
        have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
            if evenSixTargetPathIndex I p q r0 t0 u0 v0 = K then
              (1 : ℝ) else 0) := measurable_const
        exact (((((measurable_const.mul measurable_const).mul
          (heven (evenSixTargetResidualIndex I p q r0 t0 u0 v0))).mul
            hind)))
      apply Finset.measurable_sum
      intro K hK
      exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (evenSixSphereSymSliceMatrix f K U)
      (evenSixSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2) := by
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
  have hfactor (H : (Fin 6 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 6 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 6 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenSixSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 6 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenSixSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 8) f +
          (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f := by
    rw [hfactor2, evenSixSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (evenSixSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (evenSixSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, evenSixSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 8) f +
            (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
              (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 8) f +
            (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f)) := by
      dsimp [a, c]
      ring

set_option maxHeartbeats 7000000 in
lemma evenSixTargetAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 8) → Fin n) → ℝ)
    (J : Fin 6 → Fin m) :
    ∑ I : Fin (2 * s + 8) → Fin n, b I *
        (∑ p : Fin (2 * s + 8), A (J 0) (I p) *
          (∑ q : Fin (2 * s + 7), A (J 1) ((Fin.removeNth p I) q) *
            (∑ r : Fin (2 * s + 6), A (J 2)
              ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (2 * s + 5), A (J 3)
                ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                (∑ u : Fin (2 * s + 4), A (J 4)
                  ((Fin.removeNth t
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
                  (∑ v : Fin (2 * s + 3), A (J 5)
                    ((Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))))) v) *
                    (normalEvenHermiteCoeff (s + 1) *
                      evenPairProductOfProjTwo (s := s + 1)
                        (A.transpose * A)
                        (evenSixTargetResidualIndex I p q r t u v)))))))) =
      applyRectTensor A (evenSixTargetAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor evenSixTargetAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 6 → Fin n) → (Fin (2 * s + 8) → Fin n) →
      Fin (2 * s + 8) → Fin (2 * s + 7) → Fin (2 * s + 6) →
        Fin (2 * s + 5) → Fin (2 * s + 4) → Fin (2 * s + 3) → ℝ :=
    fun K I p q r t u v =>
      (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (evenSixTargetResidualIndex I p q r t u v) *
        (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0)) *
        ∏ j : Fin 6, A (J j) (K j)
  change _ = ∑ K : Fin 6 → Fin n, ∑ I, ∑ p, ∑ q, ∑ r, ∑ t, ∑ u, ∑ v,
    G K I p q r t u v
  have hswap :
      (∑ K : Fin 6 → Fin n, ∑ I : Fin (2 * s + 8) → Fin n,
        ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
          ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
            ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
              G K I p q r t u v) =
        ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
              ∑ v : Fin (2 * s + 3), ∑ K : Fin 6 → Fin n,
                G K I p q r t u v := by
    calc
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ K : Fin 6 → Fin n,
          ∑ p : Fin (2 * s + 8), ∑ q : Fin (2 * s + 7),
            ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
              ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ K : Fin 6 → Fin n, ∑ q : Fin (2 * s + 7),
            ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
              ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ K : Fin 6 → Fin n,
            ∑ r : Fin (2 * s + 6), ∑ t : Fin (2 * s + 5),
              ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ K : Fin 6 → Fin n, ∑ t : Fin (2 * s + 5),
              ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ t : Fin (2 * s + 5), ∑ K : Fin 6 → Fin n,
              ∑ u : Fin (2 * s + 4), ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
              ∑ K : Fin 6 → Fin n, ∑ v : Fin (2 * s + 3),
                G K I p q r t u v := by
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
      _ = ∑ I : Fin (2 * s + 8) → Fin n, ∑ p : Fin (2 * s + 8),
          ∑ q : Fin (2 * s + 7), ∑ r : Fin (2 * s + 6),
            ∑ t : Fin (2 * s + 5), ∑ u : Fin (2 * s + 4),
              ∑ v : Fin (2 * s + 3), ∑ K : Fin 6 → Fin n,
                G K I p q r t u v := by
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
  have hpath :
      ∑ K : Fin 6 → Fin n, G K I p q r t u v =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (evenSixTargetResidualIndex I p q r t u v)) *
          ∏ j : Fin 6, A (J j) (evenSixTargetPathIndex I p q r t u v j) := by
    dsimp [G]
    calc
      _ = ∑ K : Fin 6 → Fin n,
          ((b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
                (evenSixTargetResidualIndex I p q r t u v)) *
            (if evenSixTargetPathIndex I p q r t u v = K then 1 else 0)) *
              ∏ j : Fin 6, A (J j) (K j) := by rfl
      _ = _ := by
        rw [Finset.sum_eq_single (evenSixTargetPathIndex I p q r t u v)]
        · simp
        · intro K hK hne
          have hne' : evenSixTargetPathIndex I p q r t u v ≠ K := by
            intro h
            exact hne h.symm
          simp [hne']
        · simp
  rw [hpath]
  have hpath0 : evenSixTargetPathIndex I p q r t u v 0 = I p := by
    simp [evenSixTargetPathIndex]
  have hpath1 : evenSixTargetPathIndex I p q r t u v 1 =
      (Fin.removeNth p I) q := by
    simp only [evenSixTargetPathIndex]
    rw [show (1 : Fin 6) = Fin.succ (0 : Fin 5) by rfl, Fin.cases_succ]
    rfl
  have hpath2 : evenSixTargetPathIndex I p q r t u v 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    simp only [evenSixTargetPathIndex]
    rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl, Fin.cases_succ]
    rfl
  have hpath3 : evenSixTargetPathIndex I p q r t u v 3 =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    simp only [evenSixTargetPathIndex]
    rw [show (3 : Fin 6) = Fin.succ (2 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl, Fin.cases_succ]
    rfl
  have hpath4 : evenSixTargetPathIndex I p q r t u v 4 =
      (Fin.removeNth t
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    simp only [evenSixTargetPathIndex]
    rw [show (4 : Fin 6) = Fin.succ (3 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
    rfl
  have hpath5 : evenSixTargetPathIndex I p q r t u v 5 =
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    simp only [evenSixTargetPathIndex]
    rw [show (5 : Fin 6) = Fin.succ (4 : Fin 5) by rfl, Fin.cases_succ]
    rw [show (4 : Fin 5) = Fin.succ (3 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
  simp only [Fin.prod_univ_succ]
  rw [hpath0]
  have hpath1' : evenSixTargetPathIndex I p q r t u v (Fin.succ (0 : Fin 5)) =
      (Fin.removeNth p I) q := by
    change evenSixTargetPathIndex I p q r t u v (1 : Fin 6) = _
    exact hpath1
  rw [hpath1']
  have hpath2' :
      evenSixTargetPathIndex I p q r t u v
          (Fin.succ (Fin.succ (0 : Fin 4))) =
        (Fin.removeNth q (Fin.removeNth p I)) r := by
    change evenSixTargetPathIndex I p q r t u v (2 : Fin 6) = _
    exact hpath2
  rw [hpath2']
  have hpath3' :
      evenSixTargetPathIndex I p q r t u v
          (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))) =
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    change evenSixTargetPathIndex I p q r t u v (3 : Fin 6) = _
    exact hpath3
  rw [hpath3']
  have hpath4' :
      evenSixTargetPathIndex I p q r t u v
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))) =
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    change evenSixTargetPathIndex I p q r t u v (4 : Fin 6) = _
    exact hpath4
  rw [hpath4']
  have hpath5' :
      evenSixTargetPathIndex I p q r t u v
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))) =
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) v := by
    change evenSixTargetPathIndex I p q r t u v (5 : Fin 6) = _
    exact hpath5
  rw [hpath5']
  simp only [Fin.prod_univ_zero]
  have hJ1 : J (Fin.succ (0 : Fin 5)) = J (1 : Fin 6) := by rfl
  have hJ2 : J (Fin.succ (Fin.succ (0 : Fin 4))) = J (2 : Fin 6) := by rfl
  have hJ3 : J (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))) = J (3 : Fin 6) := by rfl
  have hJ4 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))) =
        J (4 : Fin 6) := by rfl
  have hJ5 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))) =
        J (5 : Fin 6) := by rfl
  rw [hJ1, hJ2, hJ3, hJ4, hJ5]
  ring

/-- The target-level-six projected square as a function of the projection matrix `pm` alone:
`(6!)⁻¹ ∑_K ((2s+8)!⁻¹ · (pm^{⊗6})(evenSixTargetAggregate b pm)(K))²`.  At `pm = Aᵀ A` it equals
`‖((f^{=2s+8})|_V)^{=6}‖²`. -/
def evenSixProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 8) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 6 : ℝ)⁻¹ *
    ∑ K : Fin 6 → Fin n,
      ((Nat.factorial (2 * s + 8) : ℝ)⁻¹ *
        applyTensor pm (evenSixTargetAggregate (s := s) b pm) K) ^ 2

lemma evenSixProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 8) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    evenSixProjectionForm b (projPerpMatrix θ) ≤
      (Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * s + 8) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 6 → Fin n,
          (evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (evenSixTargetAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 8) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 6 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenSixTargetAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 6 → Fin n,
          (c * evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 6 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenSixTargetAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 6 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (evenSixTargetAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 6 → Fin n,
          (evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 6 → Fin n,
          (c * evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold evenSixProjectionForm
  calc
    (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ K : Fin 6 → Fin n,
          ((Nat.factorial (2 * s + 8) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (evenSixTargetAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ K : Fin 6 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenSixTargetAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ K : Fin 6 → Fin n,
          (c * evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 6 : ℝ)⁻¹ *
        (Nat.factorial (2 * s + 8) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 6 → Fin n,
          (evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (Nat.factorial 6 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 6 → Fin n,
              (evenSixTargetAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 7000000 in
lemma norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 6
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 8) f)))‖ ^ 2 =
      evenSixProjectionForm (barycenter (2 * s + 8) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 8) → Fin n)
      (p : Fin (2 * s + 8)) (q : Fin (2 * s + 7))
      (r : Fin (2 * s + 6)) (t : Fin (2 * s + 5))
      (u : Fin (2 * s + 4)) (v : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          ((Fin.removeNth v
            (Fin.removeNth u
              (Fin.removeNth t
                (Fin.removeNth r
                  (Fin.removeNth q (Fin.removeNth p I)))))) j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (evenSixTargetResidualIndex I p q r t u v) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r
              (Fin.removeNth q (Fin.removeNth p I))))))
  simp_rw [hprod, ← hpm] at hgeneric
  have hcontract (a b c d e g : Fin m) :
      ∑ I : Fin (2 * s + 8) → Fin n, barycenter (2 * s + 8) f I *
          (∑ p : Fin (2 * s + 8), A a (I p) *
            (∑ q : Fin (2 * s + 7), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 6), A c
                ((Fin.removeNth q (Fin.removeNth p I)) r) *
                (∑ t : Fin (2 * s + 5), A d
                  ((Fin.removeNth r
                    (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∑ u : Fin (2 * s + 4), A e
                    ((Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I)))) u) *
                    (∑ v : Fin (2 * s + 3), A g
                      ((Fin.removeNth u
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I))))) v) *
                      (normalEvenHermiteCoeff (s + 1) *
                        evenPairProductOfProjTwo (s := s + 1)
                          (A.transpose * A)
                          (evenSixTargetResidualIndex I p q r t u v)))))))) =
        applyRectTensor A
          (evenSixTargetAggregate (s := s)
            (barycenter (2 * s + 8) f) (A.transpose * A))
          (targetSixIndex a b c d e g) := by
    have h0 : targetSixIndex a b c d e g 0 = a := by rfl
    have h1 : targetSixIndex a b c d e g 1 = b := by rfl
    have h2 : targetSixIndex a b c d e g 2 = c := by rfl
    have h3 : targetSixIndex a b c d e g 3 = d := by rfl
    have h4 : targetSixIndex a b c d e g 4 = e := by rfl
    have h5 : targetSixIndex a b c d e g 5 = g := by rfl
    simpa only [h0, h1, h2, h3, h4, h5] using
      (evenSixTargetAggregate_applyRectTensor (s := s) A
        (barycenter (2 * s + 8) f) (targetSixIndex a b c d e g))
  simp_rw [hcontract] at hgeneric
  have hJidx (J : Fin 6 → Fin m) :
      targetSixIndex (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) = J := by
    funext j
    fin_cases j <;> rfl
  simp_rw [hJidx] at hgeneric
  unfold evenSixProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_evenSixProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 8) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      evenSixProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 6 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenSixTargetAggregate (s := s) b pm K) := by
    unfold evenSixTargetAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    apply Finset.measurable_sum
    intro r hr
    apply Finset.measurable_sum
    intro t0 ht
    apply Finset.measurable_sum
    intro u hu
    apply Finset.measurable_sum
    intro v hv
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if evenSixTargetPathIndex I p q r t0 u v = K then (1 : ℝ) else 0) :=
      measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (evenSixTargetResidualIndex I p q r t0 u v))).mul hind
  unfold evenSixProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (evenSixTargetAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 6, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- Frame to sphere, source degree `2*s+8`, target level six: the frame average of
`‖((f^{=2s+8})|_V)^{=6}‖²` equals the sphere average of `evenSixProjectionForm` at
`projPerpMatrix θ`. -/
theorem lintegral_levelProjL2_six_even_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 8) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * s + 8) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (evenSixProjectionForm (barycenter (2 * s + 8) f) Pm)) :=
    (measurable_evenSixProjectionForm (barycenter (2 * s + 8) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 6
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 8) f)))‖ ^ 2) =
        ENNReal.ofReal (evenSixProjectionForm (barycenter (2 * s + 8) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 8) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * s + 8) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * s + 8) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma evenSixSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := ((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
    (2 * t + 4) * (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 6 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 6 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenSixSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenSixSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (evenSixSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 6 → Fin n,
        (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 6 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenSixTargetAggregate (s := t)
            (barycenter (2 * t + 8) f) pm K) := by
      unfold evenSixTargetAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r hr
      apply Finset.measurable_sum
      intro t0 ht0
      apply Finset.measurable_sum
      intro u hu
      apply Finset.measurable_sum
      intro v hv
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if evenSixTargetPathIndex I p q r t0 u v = K then (1 : ℝ) else 0) :=
        measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (evenSixTargetResidualIndex I p q r t0 u v))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 3000000 in
/-- The sphere bound for `evenSixProjectionForm`, in terms of the fourth sphere moment of one
coordinate and the Hilbert–Schmidt masses of the barycenters `b_{2t+8}(f)` and `b_{2t+6}(f)`. -/
lemma lintegral_evenSixProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * t + 8) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
                (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 8) f +
                (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 6 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 6 → Fin n,
      (evenSixTargetAggregate (s := t) (barycenter (2 * t + 8) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact evenSixSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * t + 8) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact evenSixProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 8) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (evenSixProjectionForm (barycenter (2 * t + 8) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
              (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 8) f +
              (2 * (t : ℝ) + 6) ^ 2 *
                hsNormSqBarycenter (2 * t + 6) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact evenSixSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
                (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 8) f +
                (2 * (t : ℝ) + 6) ^ 2 *
                  hsNormSqBarycenter (2 * t + 6) f)))) := rfl

/-- The constant in the target-level-six bound at source degree `2*t+8`:
`(6!)⁻¹ ((2t+8)!)⁻² ((2t+8)⋯(2t+3) c_{t+1})² (2 (2t+8)! + (2t+6)² (2t+6)!)`, where
`c_{t+1} = normalEvenHermiteCoeff (t+1)`. -/
def evenEightTargetSixLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
        (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 8) : ℝ) +
        (2 * (t : ℝ) + 6) ^ 2 * (Nat.factorial (2 * t + 6) : ℝ))

set_option maxHeartbeats 1000000 in
/-- Target level six at source degree `2*t+8`: for a uniform frame law and a `0`-homogeneous
`f ∈ L²(γⁿ)`, the frame average of `‖((f^{=2t+8})|_V)^{=6}‖²` is at most
`evenEightTargetSixLowerConst t / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_levelProjL2_six_even_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 8) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (evenEightTargetSixLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_six_even_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_evenSixProjectionForm_sphere_le hn f hf hhom
    ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    exact mul_pos hnpos (by linarith)
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 8) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 6) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 8) f +
          (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f ≤
        (2 * (Nat.factorial (2 * t + 8) : ℝ) +
          (2 * (t : ℝ) + 6) ^ 2 *
            (Nat.factorial (2 * t + 6) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 6) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 8) f +
          (2 * (t : ℝ) + 6) ^ 2 * hsNormSqBarycenter (2 * t + 6) f ≤
          2 * ((Nat.factorial (2 * t + 8) : ℝ) * N) +
            (2 * (t : ℝ) + 6) ^ 2 *
              ((Nat.factorial (2 * t + 6) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 8) : ℝ) +
          (2 * (t : ℝ) + 6) ^ 2 *
            (Nat.factorial (2 * t + 6) : ℝ)) * N := by
        ring
  set c2 : ℝ :=
    (((2 * t + 8) * (2 * t + 7) * (2 * t + 6) * (2 * t + 5) *
      (2 * t + 4) * (2 * t + 3) : ℝ) *
      normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hcpos : (0 : ℝ) ≤
      (Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2 := by
    positivity
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      ((Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            (2 * hsNormSqBarycenter (2 * t + 8) f +
              (2 * (t : ℝ) + 6) ^ 2 *
                hsNormSqBarycenter (2 * t + 6) f))) ≤
        ((Nat.factorial 6 : ℝ)⁻¹ * (Nat.factorial (2 * t + 8) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            ((2 * (Nat.factorial (2 * t + 8) : ℝ) +
              (2 * (t : ℝ) + 6) ^ 2 *
                (Nat.factorial (2 * t + 6) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hcpos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hc2pos
  refine hfinal.trans (le_of_eq ?_)
  rw [evenEightTargetSixLowerConst, hc2]
  field_simp [hDpos.ne']

end
end UniqueGames.EldanMoshkovitz
