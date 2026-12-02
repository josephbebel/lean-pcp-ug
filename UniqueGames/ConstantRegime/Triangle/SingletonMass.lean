import UniqueGames.ConstantRegime.Triangle.WeightedAcceptance

/-!
# UniqueGames.ConstantRegime.Triangle.SingletonMass

Concrete decoding corollaries for the triangle codebook.

This packages the weighted-acceptance bound from `Core6` into the practical form used in the
notes: if lazy weighted acceptance beats the bad baseline, then some singleton support has
quantitatively large mass.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleDecoding

variable {n2 n3 n4 : ℕ}

theorem triangleSingletonMass_eq_sum_singletons
    (w : Finset (Fin 3) → ℝ) :
    triangleSingletonMass w = ∑ i : Fin 3, w ({i} : Finset (Fin 3)) := by
  classical
  have hfilter :
      (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1))
        =
      ({({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} :
        Finset (Finset (Fin 3))) := by
    ext S
    constructor
    · intro hS
      have hcard : S.card = 1 := (Finset.mem_filter.mp hS).2
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      fin_cases i <;> simp
    · intro hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> simp
  unfold triangleSingletonMass
  rw [hfilter, Fin.sum_univ_three]
  simp [add_assoc]

theorem exists_singleton_mass_ge_third
    (w : Finset (Fin 3) → ℝ)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S) :
    ∃ i : Fin 3, triangleSingletonMass w / 3 ≤ w ({i} : Finset (Fin 3)) := by
  classical
  have hsum :
      triangleSingletonMass w
        =
      w ({0} : Finset (Fin 3))
        + w ({1} : Finset (Fin 3))
        + w ({2} : Finset (Fin 3)) := by
    rw [triangleSingletonMass_eq_sum_singletons]
    rw [Fin.sum_univ_three]
  by_cases h0 : triangleSingletonMass w / 3 ≤ w ({0} : Finset (Fin 3))
  · exact ⟨0, h0⟩
  by_cases h1 : triangleSingletonMass w / 3 ≤ w ({1} : Finset (Fin 3))
  · exact ⟨1, h1⟩
  refine ⟨2, ?_⟩
  have hw0 := hw_nonneg ({0} : Finset (Fin 3))
  have hw1 := hw_nonneg ({1} : Finset (Fin 3))
  have hw2 := hw_nonneg ({2} : Finset (Fin 3))
  have h0' : w ({0} : Finset (Fin 3)) < triangleSingletonMass w / 3 := by
    linarith
  have h1' : w ({1} : Finset (Fin 3)) < triangleSingletonMass w / 3 := by
    linarith
  rw [hsum]
  linarith

theorem exists_singleton_of_lazyWeightedAcceptance_gt_baseline
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (γ : ℝ)
    (Q : ℕ)
    (w : Finset (Fin 3) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hγ1 : γ < 1) :
    ∃ i : Fin 3,
      ((16 : ℝ) / (9 * (1 - γ))) *
          (triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
            - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q)))
        ≤
      w ({i} : Finset (Fin 3)) := by
  have hmass :
      ((16 : ℝ) / (3 * (1 - γ))) *
          (triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
            - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q)))
        ≤
      triangleSingletonMass w := by
    exact le_triangleSingletonMass_of_lazyWeightedAcceptance_gt_baseline
      (n2 := n2) (n3 := n3) (n4 := n4)
      (a := a) (b := b) (u := u) (v := v) (γ := γ) (Q := Q) (w := w)
      ha hb hab hu hv hw_nonneg hsum hzero hγ1
  obtain ⟨i, hi⟩ := exists_singleton_mass_ge_third (w := w) hw_nonneg
  refine ⟨i, ?_⟩
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hdiv :
      ((16 : ℝ) / (9 * (1 - γ))) *
          (triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
            - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q)))
        =
      (((16 : ℝ) / (3 * (1 - γ))) *
          (triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
            - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q)))) / 3 := by
    field_simp [hγ1.ne]
    ring
  rw [hdiv]
  exact (div_le_div_of_nonneg_right hmass (show (0 : ℝ) ≤ 3 by norm_num)).trans hi

end TriangleDecoding

end

end UniqueGames.ConstantRegime
