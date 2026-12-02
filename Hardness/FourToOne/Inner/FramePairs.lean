import Hardness.FourToOne.Inner.Shadow

/-!
# Pinned row frames and the exact-intersection pair law

In the row sampler of Sections 9-10 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect
Completeness"), the first `q'` of `D` rows are a fixed basis of `Q'` and the rest range over a
subspace; the sampled pair is `L₁ = pairFst ℓ r` and `L₂ = pairSnd h₀ ℓ r` (Equation (9.2)).
This file shows that, restricted to linearly independent row tuples in `H`, the pair `(L₁, L₂)`
is uniform among ordered pairs of `ℓ`-dimensional subspaces between `Q'` and `H` meeting in
dimension `h₀` (`finsetProb_indepRowTuples_exactPair_eq`). Without the full-rank restriction the
pair law differs from this uniform law by at most the probability `2^(D - dim W)` that the rows are
dependent (`abs_exactPair_sub_rowProb_le`). It also defines the agreement test
`TableAgreeOnMeet` of a partial table on two subspaces.
-/

namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The ordered pairs `(L₁, L₂)` of `ℓ`-dimensional subspaces with `Q ≤ Lᵢ ≤ W` (`midFinset`)
whose intersection has dimension `h`. -/
def exactPairFinset {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Finite X]
    (ℓ h : ℕ) (Q W : Submodule (ZMod 2) X) :=
  ((midFinset ℓ Q W) ×ˢ (midFinset ℓ Q W)).filter
    (fun p => Module.finrank (ZMod 2)
      (p.1 ⊓ p.2 : Submodule (ZMod 2) X) = h)

/-- For a fixed independent prefix spanning `Q'` and `D + h₀ = 2ℓ`, the pair
`(pairFst ℓ r, pairSnd h₀ ℓ r)` of a uniformly random linearly independent row tuple in `H` is
uniform on `exactPairFinset ℓ h₀ Q' H`. Each pair has the same number of preimages, a product
depending only on `q'`, `h₀`, `ℓ` and `D`. -/
theorem finsetProb_indepRowTuples_exactPair_eq (ℓ h₀ q' D : ℕ) (hq'h : q' ≤ h₀) (hh₀ℓ : h₀ < ℓ)
    (hD : D + h₀ = 2 * ℓ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hpreQ' : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < q'}) = Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre (j : ℕ))
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    finsetProb (indepRowTuples D q' pre H)
        (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))
      = finsetProb (exactPairFinset ℓ h₀ Q' H) (fun p => Ev p.1 p.2) := by
  classical
  have hℓD : ℓ ≤ D := by omega
  have hq'D : q' ≤ D := by omega
  have hpreQ'mem : ∀ j < q', pre j ∈ Q' := by
    intro j hj
    rw [← hpreQ']
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  have hupper : h₀ + (D - ℓ) = ℓ := by omega
  -- The endpoint dimensions and full-row rank force the prescribed intersection.
  have hmaps : ∀ r ∈ indepRowTuples D q' pre H,
      (pairFst ℓ r, pairSnd h₀ ℓ r) ∈ exactPairFinset ℓ h₀ Q' H := by
    intro r hr
    rw [indepRowTuples, Finset.mem_filter, mem_rowTuples] at hr
    obtain ⟨⟨hrH, hrpre⟩, hLI⟩ := hr
    have hQ'sub : ∀ S : Finset (Fin D), (∀ j : Fin D, (j : ℕ) < q' → j ∈ S) →
        Q' ≤ rowSpan r S := by
      intro S hS
      rw [← hpreQ', Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hjD : j < D := by
        have : j < q' := hj
        omega
      have hjeq : pre j = r ⟨j, hjD⟩ := (hrpre ⟨j, hjD⟩ hj).symm
      rw [hjeq]
      exact Submodule.subset_span ⟨⟨j, hjD⟩, Finset.mem_coe.2 (hS ⟨j, hjD⟩ hj), rfl⟩
    rw [exactPairFinset, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_midFinset.2 ⟨?_, ?_, ?_⟩, mem_midFinset.2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · exact hQ'sub _ fun j hj => mem_lowerRows.2 (by omega)
    · exact rowSpan_le r _ fun j _ => hrH j
    · rw [pairFst, finrank_rowSpan hLI, card_lowerRows ℓ D hℓD]
    · exact hQ'sub _ fun j hj => mem_upperRows.2 (Or.inl (by omega))
    · exact rowSpan_le r _ fun j _ => hrH j
    · rw [pairSnd, finrank_rowSpan hLI, card_upperRows h₀ ℓ D (le_of_lt hh₀ℓ) hℓD, hupper]
    · have hdim₁ : Module.finrank (ZMod 2) (pairFst ℓ r) = ℓ := by
        rw [pairFst, finrank_rowSpan hLI, card_lowerRows ℓ D hℓD]
      have hdim₂ : Module.finrank (ZMod 2) (pairSnd h₀ ℓ r) = ℓ := by
        rw [pairSnd, finrank_rowSpan hLI,
          card_upperRows h₀ ℓ D (le_of_lt hh₀ℓ) hℓD, hupper]
      have hsum : Module.finrank (ZMod 2) (pairFst ℓ r ⊔ pairSnd h₀ ℓ r : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = D := by
        rw [← pairSpan, pairSpan_eq_span_range, finrank_span_eq_card hLI, Fintype.card_fin]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (pairFst ℓ r) (pairSnd h₀ ℓ r)
      change Module.finrank (ZMod 2)
        (pairFst ℓ r ⊓ pairSnd h₀ ℓ r : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = h₀
      omega
  -- The fibre size, constant by `card_rowTuples_staged`.
  set c : ℕ := ∏ j ∈ Finset.Ico q' D,
    (2 ^ pairTargetDim h₀ ℓ j - 2 ^ pairTargetOverlap h₀ ℓ j) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [pairTargetDim, pairTargetOverlap]
    by_cases hj0 : j < h₀
    · rw [ite_eq_left hj0, ite_eq_left (by omega : j < ℓ)]
      have : (2 : ℕ) ^ j < 2 ^ h₀ := Nat.pow_lt_pow_right (by norm_num) hj0
      omega
    · rw [ite_eq_right hj0]
      by_cases hjl : j < ℓ
      · rw [ite_eq_left hjl]
        have : (2 : ℕ) ^ j < 2 ^ ℓ := Nat.pow_lt_pow_right (by norm_num) hjl
        omega
      · rw [ite_eq_right hjl]
        have : (2 : ℕ) ^ (h₀ + (j - ℓ)) < 2 ^ ℓ :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
  have hfib : ∀ p ∈ exactPairFinset ℓ h₀ Q' H,
      ((indepRowTuples D q' pre H).filter
        (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)).card = c := by
    intro p hp
    rw [exactPairFinset, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hinfrank⟩ := hp
    obtain ⟨hQ'1, h1H, h1rank⟩ := mem_midFinset.1 hp1
    obtain ⟨hQ'2, h2H, h2rank⟩ := mem_midFinset.1 hp2
    have hset : (indepRowTuples D q' pre H).filter
          (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)
        = (rowTuples D q' pre H).filter (fun r => LinearIndependent (ZMod 2) r ∧
            ∀ j : Fin D, r j ∈ pairTarget h₀ ℓ p.1 p.2 (j : ℕ)) := by
      ext r
      simp only [indepRowTuples, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmem, hLI⟩, heq⟩
        have h1 : pairFst ℓ r = p.1 := congrArg Prod.fst heq
        have h2 : pairSnd h₀ ℓ r = p.2 := congrArg Prod.snd heq
        refine ⟨hmem, hLI, fun j => ?_⟩
        rw [pairTarget]
        by_cases hj0 : (j : ℕ) < h₀
        · rw [ite_eq_left hj0]
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩
          · rw [← h1, pairFst]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_lowerRows.2 (by omega)), rfl⟩
          · rw [← h2, pairSnd]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_upperRows.2 (Or.inl hj0)), rfl⟩
        · rw [ite_eq_right hj0]
          by_cases hjl : (j : ℕ) < ℓ
          · rw [ite_eq_left hjl, ← h1, pairFst]
            exact Submodule.subset_span ⟨j, Finset.mem_coe.2 (mem_lowerRows.2 hjl), rfl⟩
          · rw [ite_eq_right hjl, ← h2, pairSnd]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_upperRows.2 (Or.inr (by omega))), rfl⟩
      · rintro ⟨hmem, hLI, hT⟩
        refine ⟨⟨hmem, hLI⟩, ?_⟩
        have h1 : pairFst ℓ r = p.1 := by
          rw [pairFst]
          refine rowSpan_eq_of_le_of_finrank hLI _ (fun j hj => ?_)
            (by rw [h1rank, card_lowerRows ℓ D hℓD])
          have hjl : (j : ℕ) < ℓ := mem_lowerRows.1 hj
          have h := hT j
          rw [pairTarget] at h
          by_cases hj0 : (j : ℕ) < h₀
          · rw [ite_eq_left hj0] at h
            exact (Submodule.mem_inf.1 h).1
          · rw [ite_eq_right hj0, ite_eq_left hjl] at h
            exact h
        have h2 : pairSnd h₀ ℓ r = p.2 := by
          rw [pairSnd]
          refine rowSpan_eq_of_le_of_finrank hLI _ (fun j hj => ?_)
            (by rw [h2rank, card_upperRows h₀ ℓ D (le_of_lt hh₀ℓ) hℓD]; omega)
          have h := hT j
          rw [pairTarget] at h
          rcases mem_upperRows.1 hj with hj0 | hjl
          · rw [ite_eq_left hj0] at h
            exact (Submodule.mem_inf.1 h).2
          · rw [ite_eq_right (by omega : ¬ (j : ℕ) < h₀), ite_eq_right (by omega : ¬ (j : ℕ) < ℓ)] at h
            exact h
        exact Prod.ext h1 h2
    rw [hset, hcdef]
    refine card_rowTuples_staged q' pre H (pairTarget h₀ ℓ p.1 p.2) (pairTargetDim h₀ ℓ)
      (pairTargetOverlap h₀ ℓ) ?_ ?_ ?_ hpreLI ?_ D hq'D
    · intro j
      rw [pairTarget]
      by_cases hj0 : j < h₀
      · rw [ite_eq_left hj0]
        exact le_trans inf_le_left h1H
      · rw [ite_eq_right hj0]
        by_cases hjl : j < ℓ
        · rw [ite_eq_left hjl]; exact h1H
        · rw [ite_eq_right hjl]; exact h2H
    · intro j
      rw [pairTarget, pairTargetDim]
      by_cases hj0 : j < h₀
      · rw [ite_eq_left hj0, ite_eq_left hj0]
        exact hinfrank
      · rw [ite_eq_right hj0, ite_eq_right hj0]
        by_cases hjl : j < ℓ
        · rw [ite_eq_left hjl]; exact h1rank
        · rw [ite_eq_right hjl]; exact h2rank
    · intro j hj
      rw [pairTarget, ite_eq_left (by omega : j < h₀)]
      exact Submodule.mem_inf.2 ⟨hQ'1 (hpreQ'mem j hj), hQ'2 (hpreQ'mem j hj)⟩
    · intro m' hm' r' hr'
      rw [Finset.mem_filter] at hr'
      exact finrank_pairTarget_inf h₀ ℓ m' (le_of_lt hh₀ℓ) h1rank hinfrank r' hr'.2.1 hr'.2.2
  -- Both cardinalities are `c` times the corresponding pair count.
  have hcard1 : (indepRowTuples D q' pre H).card = (exactPairFinset ℓ h₀ Q' H).card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul]
  have hmaps2 : ∀ r ∈ (indepRowTuples D q' pre H).filter
      (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r)),
      (pairFst ℓ r, pairSnd h₀ ℓ r) ∈ (exactPairFinset ℓ h₀ Q' H).filter (fun p => Ev p.1 p.2) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    exact Finset.mem_filter.2 ⟨hmaps r hr.1, hr.2⟩
  have hcard2 : ((indepRowTuples D q' pre H).filter
      (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))).card
      = ((exactPairFinset ℓ h₀ Q' H).filter (fun p => Ev p.1 p.2)).card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hterm : ∀ p ∈ (exactPairFinset ℓ h₀ Q' H).filter (fun p => Ev p.1 p.2),
        (((indepRowTuples D q' pre H).filter
          (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))).filter
          (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)).card = c := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [← hfib p hp.1]
      congr 1
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr, -⟩, heq⟩
        exact ⟨hr, heq⟩
      · rintro ⟨hr, heq⟩
        have h1 : pairFst ℓ r = p.1 := congrArg Prod.fst heq
        have h2 : pairSnd h₀ ℓ r = p.2 := congrArg Prod.snd heq
        exact ⟨⟨hr, by rw [h1, h2]; exact hp.2⟩, heq⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [finsetProb_apply, finsetProb_apply, hcard1, hcard2]
  have hcR : ((c : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    exact ne_of_gt this
  push_cast
  rw [mul_div_mul_right _ _ hcR]

/-- For the pinned row sampler in `W ≥ Q'`, the probability of any event of the pair
`(pairFst ℓ r, pairSnd h₀ ℓ r)` differs from its probability under the uniform law on
`exactPairFinset ℓ h₀ Q' W` by at most `(1/2)^(dim W - D)`, the bound on the probability that
the rows are linearly dependent. -/
theorem abs_exactPair_sub_rowProb_le (ℓ h₀ q' D : ℕ)
    (hq'h : q' ≤ h₀) (hh₀ℓ : h₀ < ℓ) (hD : D + h₀ = 2 * ℓ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpreQ' : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < q'}) = Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre (j : ℕ))
    (hQW : Q' ≤ W)
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) →
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    |finsetProb (exactPairFinset ℓ h₀ Q' W) (fun p => Ev p.1 p.2) -
      finsetProb (rowSampleFinset D q' pre W)
        (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))| ≤
      (1 / 2 : ℝ) ^ (Module.finrank (ZMod 2) W - D) := by
  have hq'D : q' ≤ D := by omega
  have hpreW : ∀ j < q', pre j ∈ W := by
    intro j hj
    apply hQW
    rw [← hpreQ']
    exact Submodule.subset_span ⟨j,hj,rfl⟩
  have hne := rowSampleFinset_nonempty D q' pre hpreW
  have hlaw := finsetProb_indepRowTuples_exactPair_eq ℓ h₀ q' D hq'h hh₀ℓ hD
    pre (H := W) hpreQ' hpreLI Ev
  rw [← hlaw]
  exact abs_condProb_rowRank_sub_finsetProb_le q' D hq'D pre W hpreW hpreLI hne _

/-- The edge test of a partial table `F` on two subspaces: the entry at `L₁` is present and the
entries at `L₁` and `L₂` restrict to the same functional on `L₁ ⊓ L₂` (so the entry at `L₂` is
present too). -/
def TableAgreeOnMeet {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    (F : (L : Submodule (ZMod 2) X) → Option (L →ₗ[ZMod 2] ZMod 2))
    (L₁ L₂ : Submodule (ZMod 2) X) : Prop :=
  (F L₁).map (restrictFunctional (inf_le_left : L₁ ⊓ L₂ ≤ L₁)) =
    (F L₂).map (restrictFunctional (inf_le_right : L₁ ⊓ L₂ ≤ L₂)) ∧ F L₁ ≠ none

/-- Two entries carrying the same local functional agree on their intersection. -/
theorem TableAgreeOnMeet.of_tableAgrees
    {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    {F : (L : Submodule (ZMod 2) X) → Option (L →ₗ[ZMod 2] ZMod 2)}
    {W L₁ L₂ : Submodule (ZMod 2) X}
    {f : W →ₗ[ZMod 2] ZMod 2} (h₁ : TableAgrees F f L₁) (h₂ : TableAgrees F f L₂) :
    TableAgreeOnMeet F L₁ L₂ := by
  obtain ⟨hL₁,h₁⟩ := h₁
  obtain ⟨hL₂,h₂⟩ := h₂
  unfold TableAgreeOnMeet
  rw [h₁,h₂]
  refine ⟨?_,by simp⟩
  simp only [Option.map_some,Option.some.injEq]
  ext v
  rfl

end
end Hardness.FourToOne.Inner
