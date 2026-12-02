import Probability.FDist.Pi.Basic

/-!
# Injective coordinate projections of finite product distributions

The random-CSP construction samples one independent bit for every incidence and label pair.  A
fixed assignment selects at most one coordinate for each incidence, so its selected-bit vector is
again a product distribution.  This file records that finite marginal law explicitly.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

/-- Restricting a product distribution of bits `∏ₖ κ k` along an injective map `g : ι → K`
gives the product distribution `∏ᵢ κ (g i)`. -/
theorem pi_map_injective_bool {K ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (κ : K → FDist Bool) (g : ι → K) (hg : Function.Injective g) :
    (FDist.pi κ).map (fun ω => fun i => ω (g i)) =
      FDist.pi (fun i => κ (g i)) := by
  classical
  apply FDist.ext
  intro y
  let E : K → Bool → Prop := fun k b => ∀ i, g i = k → b = y i
  have hevent : ∀ ω : K → Bool,
      (fun i => ω (g i)) = y ↔ ∀ k, E k (ω k) := by
    intro ω
    constructor
    · intro h k i hgi
      have hi := congrFun h i
      simpa [E, ← hgi] using hi
    · intro h
      funext i
      exact h (g i) i rfl
  rw [FDist.map_apply]
  rw [FDist.probNNReal_congr (FDist.pi κ) (E := fun ω => (fun i => ω (g i)) = y)
    (F := fun ω => ∀ k, E k (ω k)) hevent]
  rw [FDist.pi_probNNReal_forall (κ := κ) (E := E)]
  let I : Finset K := (Finset.univ : Finset ι).image g
  have hout (k : K) (hk : k ∉ I) :
      (κ k).probNNReal (E k) = 1 := by
    rw [← FDist.probNNReal_true (κ k)]
    apply FDist.probNNReal_congr
    intro b
    constructor
    · intro _
      trivial
    · intro _ i hgi
      exfalso
      apply hk
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hgi⟩
  have hin (i : ι) :
      (κ (g i)).probNNReal (E (g i)) = (κ (g i)).p (y i) := by
    calc
      (κ (g i)).probNNReal (E (g i)) =
          (κ (g i)).probNNReal (fun b => b = y i) := by
        apply FDist.probNNReal_congr
        intro b
        constructor
        · intro h
          exact h i rfl
        · intro h j hj
          have hji : j = i := hg hj
          simpa [hji] using h
      _ = (κ (g i)).p (y i) := by
        unfold FDist.probNNReal
        rw [Finset.sum_eq_single (y i)]
        · simp
        · intro b _hb hne
          simp [hne]
        · intro hmem
          simp at hmem
  rw [← Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset K)) (p := fun k => k ∈ I)
    (f := fun k => (κ k).probNNReal (E k))]
  have hprod_in :
      ∏ k ∈ (Finset.univ : Finset K) with k ∈ I, (κ k).probNNReal (E k) =
        ∏ i : ι, (κ (g i)).p (y i) := by
    rw [show (Finset.univ : Finset K).filter (fun k => k ∈ I) = I by
      ext k
      simp [I]]
    rw [show I = (Finset.univ : Finset ι).image g by rfl]
    rw [Finset.prod_image hg.injOn]
    simp_rw [hin]
  have hprod_out :
      ∏ k ∈ (Finset.univ : Finset K) with ¬k ∈ I, (κ k).probNNReal (E k) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    exact hout k (by simpa using hk)
  rw [hprod_in, hprod_out, mul_one]
  simp [FDist.pi_apply]

end FDist

end

end Probability
