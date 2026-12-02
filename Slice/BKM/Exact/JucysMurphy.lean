import Slice.BKM.Exact.TranspositionEnergy
import Mathlib.Data.Fin.Embedding
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Jucys–Murphy elements in the symmetric-group algebra

The element at a point is the sum of the transpositions with that point as
larger endpoint. The sum of their squares counts each three-cycle once and
counts one identity term per transposition.
-/

namespace Slice.BKM.Exact

open scoped BigOperators Classical

noncomputable section

/-- The Jucys–Murphy element `J_k = ∑_{i < k} (i k)` in the group algebra of `S_N`. -/

noncomputable def jucysMurphy (N : ℕ) (k : Fin N) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (Equiv.swap i k)

lemma viaEmbeddingHom_castSucc_swap (N : ℕ) (x k : Fin N) :
    Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)) (Equiv.swap x k) =
      Equiv.swap x.castSucc k.castSucc := by
  apply Equiv.Perm.ext
  intro y
  rcases Fin.eq_castSucc_or_eq_last y with ⟨z, rfl⟩ | rfl
  · rw [Equiv.Perm.viaEmbeddingHom_apply]
    change ((Equiv.swap x k).viaEmbedding Fin.castSuccEmb) (Fin.castSuccEmb z) = _
    rw [Equiv.Perm.viaEmbedding_apply]
    simp only [Equiv.swap_apply_def]
    by_cases hzx : z = x <;> by_cases hzk : z = k <;>
      simp_all [Fin.castSucc_inj]
  · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem]
    · symm
      apply Equiv.swap_apply_of_ne_of_ne <;>
        exact (Fin.castSucc_ne_last _).symm
    · rintro ⟨z, hz⟩
      exact Fin.castSucc_ne_last z hz

lemma jucysMurphy_castSucc (N : ℕ) (k : Fin N) :
    jucysMurphy (N + 1) (Fin.castSucc k) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)))
        (jucysMurphy N k) := by
  unfold jucysMurphy
  rw [map_sum]
  symm
  apply Finset.sum_bij (fun x hx => x.castSucc)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mpr
      (Finset.mem_filter.mp hx).2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    exact Fin.castSucc_injective _ h
  · intro b hb
    have hb' : b < k.castSucc := (Finset.mem_filter.mp hb).2
    have hlast : b ≠ Fin.last N := Fin.ne_last_of_lt hb'
    obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨a, ?_, ha⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mp (ha ▸ hb')⟩
  · intro x hx
    rw [MonoidAlgebra.mapDomainAlgHom_apply]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [viaEmbeddingHom_castSucc_swap]

lemma jucysMurphy_last (N : ℕ) :
    jucysMurphy (N + 1) (Fin.last N) =
      ∑ i : Fin N, MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
        (Equiv.swap i.castSucc (Fin.last N)) := by
  unfold jucysMurphy
  symm
  apply Finset.sum_bij (fun x hx => x.castSucc)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last x⟩
  · intro x₁ hx₁ x₂ hx₂ h
    exact Fin.castSucc_injective _ h
  · intro b hb
    have hlast : b ≠ Fin.last N := Fin.ne_last_of_lt (Finset.mem_filter.mp hb).2
    obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hlast
    exact ⟨a, Finset.mem_univ _, ha⟩
  · intro x hx
    rfl

lemma jucysMurphy_last_eq_sumTranspositions_sub (N : ℕ) :
    jucysMurphy (N + 1) (Fin.last N) =
      transpositionClassSum (N + 1) -
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)))
          (transpositionClassSum N) := by
  have hemb :
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)))
          (transpositionClassSum N) =
        ∑ p ∈ (Finset.univ.filter
            (fun p : Fin N × Fin N => p.1 < p.2)),
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
            (Equiv.swap p.1.castSucc p.2.castSucc) := by
    unfold transpositionClassSum appendixTranspositionPairs appendixPairTerm appendixSwapPair
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [MonoidAlgebra.mapDomainAlgHom_apply]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [viaEmbeddingHom_castSucc_swap]
  rw [hemb, jucysMurphy_last N]
  unfold transpositionClassSum appendixTranspositionPairs appendixPairTerm appendixSwapPair
  have hfirst :
      (∑ p ∈ (Finset.univ.filter
          (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2)).filter
            (fun p => p.2 ≠ Fin.last N),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1 p.2)) =
        ∑ p ∈ (Finset.univ.filter
          (fun p : Fin N × Fin N => p.1 < p.2)),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1.castSucc p.2.castSucc) := by
    symm
    apply Finset.sum_bij
      (fun p hp => (p.1.castSucc, p.2.castSucc))
    · intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨?_, Fin.castSucc_ne_last _⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mpr
        (Finset.mem_filter.mp hp).2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h₁ : p₁.1.castSucc = p₂.1.castSucc := congrArg Prod.fst h
      have h₂ : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.snd h
      exact Prod.ext (Fin.castSucc_injective _ h₁) (Fin.castSucc_injective _ h₂)
    · intro q hq
      have hqpair : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq2last : q.2 ≠ Fin.last N := (Finset.mem_filter.mp hq).2
      have hq1last : q.1 ≠ Fin.last N := Fin.ne_last_of_lt hqpair
      obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hq1last
      obtain ⟨b, hb⟩ := Fin.eq_castSucc_of_ne_last hq2last
      refine ⟨(a, b), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mp
          (ha ▸ hb ▸ hqpair)⟩
      · exact Prod.ext ha hb
    · intro p hp
      rfl
  have hlast :
      (∑ p ∈ (Finset.univ.filter
          (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2)).filter
            (fun p => p.2 = Fin.last N),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1 p.2)) =
        ∑ i : Fin N, MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap i.castSucc (Fin.last N)) := by
    symm
    apply Finset.sum_bij (fun i hi => (i.castSucc, Fin.last N))
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
    · intro i₁ hi₁ i₂ hi₂ h
      exact Fin.castSucc_injective _ (congrArg Prod.fst h)
    · intro p hp
      have hpair : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlast' : p.2 = Fin.last N := (Finset.mem_filter.mp hp).2
      have h1last : p.1 ≠ Fin.last N := Fin.ne_last_of_lt (hlast' ▸ hpair)
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last h1last
      refine ⟨i, Finset.mem_univ _, ?_⟩
      exact Prod.ext hi hlast'.symm
    · intro i hi
      rfl
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter
      (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2))
    (fun p => p.2 = Fin.last N)]
  rw [hlast, hfirst]
  abel

/-- The Jucys–Murphy square sum `∑_k J_k²`. -/
noncomputable def jucysMurphySquareSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ k : Fin N, jucysMurphy N k * jucysMurphy N k

lemma jucysMurphySquareSum_succ (N : ℕ) :
    jucysMurphySquareSum (N + 1) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)))
        (jucysMurphySquareSum N) +
      jucysMurphy (N + 1) (Fin.last N) *
        jucysMurphy (N + 1) (Fin.last N) := by
  unfold jucysMurphySquareSum
  rw [Fin.sum_univ_succAbove
    (fun k : Fin (N + 1) => jucysMurphy (N + 1) k *
      jucysMurphy (N + 1) k) (Fin.last N)]
  rw [Fin.succAbove_last]
  have hlow :
      (∑ k : Fin N,
        jucysMurphy (N + 1) k.castSucc *
          jucysMurphy (N + 1) k.castSucc) =
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := N)))
          (∑ k : Fin N, jucysMurphy N k * jucysMurphy N k) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [jucysMurphy_castSucc N k, map_mul]
  rw [hlow]
  ac_rfl

lemma jucysMurphySquareSum_expand (N : ℕ) :
    jucysMurphySquareSum N =
      ∑ k : Fin N,
        ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
          ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)),
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
              (Equiv.swap i k * Equiv.swap j k) := by
  unfold jucysMurphySquareSum jucysMurphy
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]

lemma jucysMurphySquareSum_split (N : ℕ) :
    jucysMurphySquareSum N =
      (∑ k : Fin N,
        (Finset.univ.filter (fun i : Fin N => i < k)).card •
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
      (∑ k : Fin N,
        ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
          ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)).filter
            (fun j => i ≠ j),
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (Equiv.swap i k * Equiv.swap j k)) := by
  rw [jucysMurphySquareSum_expand, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin N => j < k)) (fun j : Fin N => j = i)
    (fun j => MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (Equiv.swap i k * Equiv.swap j k))]
  rw [Finset.filter_eq']
  simp only [hi, ite_true, Finset.sum_singleton]
  simp [Equiv.swap_mul_self, eq_comm]

lemma jucysMurphySquareSum_eq_classSum (N : ℕ) :
    jucysMurphySquareSum N =
      (appendixTranspositionPairs N).card •
          (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
        appendixThreeCycleClassSum N := by
  rw [jucysMurphySquareSum_split, appendixJucysDiagonalSum_eq_card,
    appendixJucysOffDiagonalSum_eq_threeCycleClassSum]

end

end Slice.BKM.Exact
