import Slice.LowDegreeTest.Lemma62.Claim65AgreementBound

/-!
# TR26-152 Claim 6.5 for an arbitrary star pair

Claim 6.5 of TR26-152 compares the local polynomials attached to two edges of the family used in
Lemma 6.2. This file treats a star pair: two edges `{center, leaf₁}` and `{center, leaf₂}` sharing
the endpoint `center`, with arbitrary (not canonical) coordinates, so that the result can be
applied to every pair of edges of a star in Claim 6.9. The main result,
`claim65_starPair_agreement`, says that if `f` is `delta`-close to both lifted local polynomials
on their mismatch fibers, with `delta ≤ 2^{-(2d+6)}`, then the two lifts agree everywhere on each
overlap fiber.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The mismatch fiber of the edge `{i, j}`: all points `(x, T)` of
`BooleanCube n₁ × Slice (2 * n) n` such that `T` contains exactly one of `i`, `j`. -/
def claim65_edgeMismatchFiber
    {n₁ n : ℕ} (i j : Fin (2 * n)) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  (Finset.univ : Finset (BooleanCube n₁)).product
    ((Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T => ¬ (i ∈ T.1 ↔ j ∈ T.1)))

/-- The overlap fiber of the star pair `{center, leaf₁}`, `{center, leaf₂}`: for `b = 0` the points
whose slice part contains both leaves and not the center, for `b = 1` those containing the center
and neither leaf. It lies in both edges' mismatch fibers. -/
def claim65_starPairOverlapFiber
    {n₁ n : ℕ} (center leaf₁ leaf₂ : Fin (2 * n)) (b : Fin 2) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  if b = 0 then
    (Finset.univ : Finset (BooleanCube n₁)).product
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => {leaf₁, leaf₂} ⊆ T.1 ∧ T.1 ∩ {center} = ∅))
  else
    (Finset.univ : Finset (BooleanCube n₁)).product
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => {center} ⊆ T.1 ∧ T.1 ∩ {leaf₁, leaf₂} = ∅))

lemma claim65_edgeMismatchFiber_card
    {n₁ n : ℕ} (i j : Fin (2 * n)) (hij : i ≠ j) :
    (claim65_edgeMismatchFiber (n₁ := n₁) i j).card =
      2 ^ n₁ * (2 * (2 * n - 2).choose (n - 1)) := by
  rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod,
    Finset.card_product,
    claim61_slice_mismatch_card hij]
  simp [BooleanCube]

lemma claim65_starPairOverlapFiber_card
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂) (b : Fin 2) :
    (claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).card =
      2 ^ n₁ * (2 * n - 3).choose (n - 1) := by
  fin_cases b
  · have hdisjoint :
        Disjoint ({leaf₁, leaf₂} : Finset (Fin (2 * n))) {center} := by
      rw [Finset.disjoint_left]
      simp [Ne.symm hc₁, Ne.symm hc₂]
    have hslice := claim65_slice_fixed_membership_card
      (N := 2 * n) (r := n)
      ({leaf₁, leaf₂} : Finset (Fin (2 * n))) {center}
      hdisjoint (by simp [h₁₂]; omega)
    have hchoose :
        (2 * n - 2 - 1).choose (n - 2) =
          (2 * n - 3).choose (n - 1) := by
      have hN : 2 * n - 2 - 1 = 2 * n - 3 := by omega
      have hk : (2 * n - 3) - (n - 2) = n - 1 := by omega
      calc
        (2 * n - 2 - 1).choose (n - 2) =
            (2 * n - 3).choose (n - 2) := by rw [hN]
        _ = (2 * n - 3).choose ((2 * n - 3) - (n - 2)) := by
          symm
          exact Nat.choose_symm (by omega)
        _ = (2 * n - 3).choose (n - 1) := by rw [hk]
    change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {leaf₁, leaf₂} ⊆ T.1 ∧ T.1 ∩ {center} = ∅))).card = _
    rw [Finset.product_eq_sprod, Finset.card_product]
    simp only [Finset.card_univ]
    rw [hslice]
    simp [h₁₂, hchoose, BooleanCube]
  · have hdisjoint :
        Disjoint ({center} : Finset (Fin (2 * n)))
          ({leaf₁, leaf₂} : Finset (Fin (2 * n))) := by
      rw [Finset.disjoint_left]
      simp [hc₁, hc₂]
    have hslice := claim65_slice_fixed_membership_card
      (N := 2 * n) (r := n)
      ({center} : Finset (Fin (2 * n)))
      ({leaf₁, leaf₂} : Finset (Fin (2 * n)))
      hdisjoint (by simp; omega)
    change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {center} ⊆ T.1 ∧ T.1 ∩ {leaf₁, leaf₂} = ∅))).card = _
    rw [Finset.product_eq_sprod, Finset.card_product]
    simp only [Finset.card_univ]
    rw [hslice]
    simp [h₁₂, BooleanCube]
    have hN : 2 * n - 1 - 2 = 2 * n - 3 := by omega
    rw [hN]

lemma claim65_starPairOverlapFiber_subset_mismatch
    {n₁ n : ℕ} (center leaf₁ leaf₂ : Fin (2 * n))
    (b : Fin 2) :
    claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b ⊆
      claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁ ∩
        claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂ := by
  intro z hz
  rcases z with ⟨x, T⟩
  by_cases hb : b = 0
  · rw [claim65_starPairOverlapFiber, ite_eq_left hb] at hz
    simp only [Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hz
    rcases hz with ⟨hleaves, hcenter⟩
    have hc : center ∉ T.1 := by
      intro h
      have hmem : center ∈ T.1 ∩ {center} := by simp [h]
      rw [hcenter] at hmem
      simp at hmem
    have hl₁ : leaf₁ ∈ T.1 := hleaves (by simp)
    have hl₂ : leaf₂ ∈ T.1 := hleaves (by simp)
    simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod, hc, hl₁, hl₂]
  · rw [claim65_starPairOverlapFiber, ite_eq_right hb] at hz
    simp only [Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hz
    rcases hz with ⟨hcenter, hleaves⟩
    have hc : center ∈ T.1 := hcenter (by simp)
    have hl₁ : leaf₁ ∉ T.1 := by
      intro h
      have hmem : leaf₁ ∈ T.1 ∩ {leaf₁, leaf₂} := by simp [h]
      rw [hleaves] at hmem
      simp at hmem
    have hl₂ : leaf₂ ∉ T.1 := by
      intro h
      have hmem : leaf₂ ∈ T.1 ∩ {leaf₁, leaf₂} := by simp [h]
      rw [hleaves] at hmem
      simp at hmem
    simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod, hc, hl₁, hl₂]

/-- If `f` disagrees with `q₁` and `q₂` on at most a `delta` fraction of the respective mismatch
fibers, then `q₁` and `q₂` disagree on at most an `8 * delta` fraction of each star overlap
fiber. -/
lemma claim65_starPair_overlap_disagreement_card_le
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂) (b : Fin 2) (delta : ℝ)
    (f q₁ q₂ : BooleanCube n₁ × Slice (2 * n) n → G)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).filter
        (fun z => f z ≠ q₁ z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).filter
        (fun z => f z ≠ q₂ z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).card)
    (hdelta : 0 ≤ delta) :
    (((claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
      8 * delta *
        (claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).card := by
  let E := claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b
  let S₁ := claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁
  let S₂ := claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂
  have hsub := claim65_starPairOverlapFiber_subset_mismatch
    (n₁ := n₁) center leaf₁ leaf₂ b
  have hES₁ : E ⊆ S₁ := by
    intro z hz
    exact (Finset.mem_inter.mp (hsub hz)).1
  have hES₂ : E ⊆ S₂ := by
    intro z hz
    exact (Finset.mem_inter.mp (hsub hz)).2
  have hS₁cardNat : S₁.card = 4 * E.card := by
    dsimp [S₁, E]
    rw [claim65_edgeMismatchFiber_card center leaf₁ hc₁,
      claim65_starPairOverlapFiber_card hn center leaf₁ leaf₂ hc₁ hc₂ h₁₂ b,
      claim65_star_choose_two_mul hn]
    ring
  have hS₁card :
      (S₁.card : ℝ) = 4 * (E.card : ℝ) := by
    exact_mod_cast hS₁cardNat
  have hS₂cardNat : S₂.card = 4 * E.card := by
    dsimp [S₂, E]
    rw [claim65_edgeMismatchFiber_card center leaf₂ hc₂,
      claim65_starPairOverlapFiber_card hn center leaf₁ leaf₂ hc₁ hc₂ h₁₂ b,
      claim65_star_choose_two_mul hn]
    ring
  have hS₂card :
      (S₂.card : ℝ) = 4 * (E.card : ℝ) := by
    exact_mod_cast hS₂cardNat
  have hmain := claim65_overlap_disagreement_card_le
    (E := E) (H := E) (S₁ := S₁) (S₂ := S₂)
    (f := f) (q₁ := q₁) (q₂ := q₂)
    (hEH := Finset.Subset.rfl)
    (hHS₁ := hES₁) (hHS₂ := hES₂)
    (kappa := 1) (eta := 4) (delta := delta)
    (heta := by norm_num) (hdelta := hdelta)
    (hH := by norm_num)
    (hS₁ := by rw [hS₁card])
    (hS₂ := by rw [hS₂card])
    (hbad₁ := by simpa [S₁] using hbad₁)
    (hbad₂ := by simpa [S₂] using hbad₂)
  calc
    ((claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).filter
      (fun z => q₁ z ≠ q₂ z)).card ≤
        2 * 1 * 4 * delta *
          (claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).card := by
      simpa [E] using hmain
    _ = 8 * delta *
        (claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).card := by
      ring

/-- Distance lemma on a star overlap fiber: if the lifts of two polynomials `p`, `q` of degree at
most `d` disagree somewhere on the overlap fiber, they disagree on at least a `2^{-2d}` fraction
of it. -/
lemma claim65_starPair_disagreement_prob_ge
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3)
    (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂) (b : Fin 2)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne :
      ((claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z ≠
            claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z)).Nonempty) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z ≠
            claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z)).card : ℚ) /
        ((claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).card : ℚ) := by
  classical
  let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
    fun z =>
      claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z ≠
        claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z
  have filter_card_eq_of_equiv
      {β : Type} [Fintype β] [DecidableEq β]
      (E : Finset (BooleanCube n₁ × Slice (2 * n) n))
      (carrier : BooleanCube n₁ × Slice (2 * n) n → Prop)
      (e : β ≃ {z : BooleanCube n₁ × Slice (2 * n) n // carrier z})
      (hcarrier : ∀ z, carrier z ↔ z ∈ E) :
      (E.filter bad).card =
        ((Finset.univ : Finset β).filter (fun z => bad (e z).1)).card := by
    let ef :
        {z : β // bad (e z).1} ≃
          {z : BooleanCube n₁ × Slice (2 * n) n // z ∈ E.filter bad} :=
      { toFun := fun z =>
          ⟨(e z.1).1, Finset.mem_filter.mpr
            ⟨(hcarrier _).mp (e z.1).property, z.property⟩⟩
        invFun := fun z =>
          ⟨e.symm ⟨z.1, (hcarrier _).mpr (Finset.mem_filter.mp z.property).1⟩,
            by simpa using (Finset.mem_filter.mp z.property).2⟩
        left_inv := by
          intro z
          apply Subtype.ext
          simp
        right_inv := by
          intro z
          apply Subtype.ext
          change (e (e.symm ⟨z.1, _⟩)).1 = z.1
          exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, _⟩) }
    calc
      (E.filter bad).card =
          Fintype.card {z // z ∈ E.filter bad} := (Fintype.card_coe _).symm
      _ = Fintype.card {z : β // bad (e z).1} :=
        (Fintype.card_congr ef).symm
      _ = ((Finset.univ : Finset β).filter
          (fun z => bad (e z).1)).card := by
        rw [Fintype.card_subtype]
  by_cases hb : b = 0
  · let pset : Finset (Fin (2 * n)) := {leaf₁, leaf₂}
    let qset : Finset (Fin (2 * n)) := {center}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, Ne.symm hc₁, Ne.symm hc₂]
    have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, h₁₂]
      omega
    have hpr : pset.card + (n - 2) = n := by
      simp [pset, h₁₂]
      omega
    have hs : n - 2 = (2 * n - 3) / 2 := by omega
    let e :
        BooleanCube n₁ × Slice (2 * n - 3) (n - 2) ≃
          {z : BooleanCube n₁ × Slice (2 * n) n //
            fixedEndpointFiberPredicate pset qset z.2} :=
      productSubtypeFiberEquiv
        (fixedEndpointSliceEquiv pset qset hdisjoint hcard hpr)
        (fun _ => Iff.rfl)
    let evalP : BooleanCube n₁ × Slice (2 * n - 3) (n - 2) → G :=
      fun z => GroupPolynomial.eval p
        (fun w => claim65_fixedEndpointEdgeCoordinate center leaf₁
          pset qset hdisjoint hcard hpr false w.1 w.2) z
    let evalQ : BooleanCube n₁ × Slice (2 * n - 3) (n - 2) → G :=
      fun z => GroupPolynomial.eval q
        (fun w => claim65_fixedEndpointEdgeCoordinate center leaf₂
          pset qset hdisjoint hcard hpr false w.1 w.2) z
    have hiff : ∀ z, bad (e z).1 ↔ evalP z ≠ evalQ z := by
      intro z
      have hmap : (e z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
        rfl
      rw [hmap]
      dsimp [bad, evalP, evalQ]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        center leaf₁ hc₁ pset qset hdisjoint hcard hpr
        (by omega) false
        (by simp) (by simp [qset]) (by simp) (by simp [pset]) z.1 z.2 p]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        center leaf₂ hc₂ pset qset hdisjoint hcard hpr
        (by omega) false
        (by simp) (by simp [qset]) (by simp) (by simp [pset]) z.1 z.2 q]
    have hcarrier : ∀ z,
        fixedEndpointFiberPredicate pset qset z.2 ↔
          z ∈ claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b := by
      intro z
      rcases z with ⟨x, T⟩
      simp [claim65_starPairOverlapFiber, hb, Finset.product_eq_sprod,
        fixedEndpointFiberPredicate, pset, qset]
    have hcard_eq :
        ((claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).filter bad).card =
          ((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
            (fun z => evalP z ≠ evalQ z)).card := by
      calc
        _ = ((Finset.univ : Finset
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
              (fun z => bad (e z).1)).card := by
          exact filter_card_eq_of_equiv _ _ e hcarrier
        _ = _ := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro z hz
          exact hiff z
    have hres_ne : ∃ z, evalP z ≠ evalQ z := by
      have hpos : 0 < ((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
        rw [← hcard_eq]
        exact Finset.card_pos.mpr (by simpa [bad] using hne)
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hlower := claim65_fixedEndpoint_pair_disagreement_prob_ge
      center leaf₁ center leaf₂ pset qset hdisjoint hcard hpr hs hN
      false false p q hp hq hres_ne
    have hden :
        Fintype.card (BooleanCube n₁ × Slice (2 * n - 3) (n - 2)) =
          (claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b).card := by
      calc
        _ = Fintype.card
            {z : BooleanCube n₁ × Slice (2 * n) n //
              fixedEndpointFiberPredicate pset qset z.2} :=
          Fintype.card_congr e
        _ = _ := by
          rw [Fintype.card_subtype]
          apply congrArg Finset.card
          ext z
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
            using hcarrier z
    simpa [bad] using (show
      (1 / 2 : ℚ) ^ (2 * d) ≤
        (((claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).filter bad).card : ℚ) /
          ((claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b).card : ℚ) by
      calc
        _ ≤ (((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
            (fun z => evalP z ≠ evalQ z)).card : ℚ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 2)) : ℚ) := hlower
        _ = _ := by rw [hcard_eq, hden])



  · let pset : Finset (Fin (2 * n)) := {center}
    let qset : Finset (Fin (2 * n)) := {leaf₁, leaf₂}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, hc₁, hc₂]
    have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, h₁₂]
      omega
    have hpr : pset.card + (n - 1) = n := by
      simp [pset]
      omega
    have hs : n - 2 = (2 * n - 3) / 2 := by omega
    have hupperSize : n - 1 = (2 * n - 3) - (n - 2) := by omega
    let e :
        BooleanCube n₁ × Slice (2 * n - 3) (n - 1) ≃
          {z : BooleanCube n₁ × Slice (2 * n) n //
            fixedEndpointFiberPredicate pset qset z.2} :=
      productSubtypeFiberEquiv
        (fixedEndpointSliceEquiv pset qset hdisjoint hcard hpr)
        (fun _ => Iff.rfl)
    let evalP : BooleanCube n₁ × Slice (2 * n - 3) (n - 1) → G :=
      fun z => GroupPolynomial.eval p
        (fun w => claim65_fixedEndpointEdgeCoordinate center leaf₁
          pset qset hdisjoint hcard hpr true w.1 w.2) z
    let evalQ : BooleanCube n₁ × Slice (2 * n - 3) (n - 1) → G :=
      fun z => GroupPolynomial.eval q
        (fun w => claim65_fixedEndpointEdgeCoordinate center leaf₂
          pset qset hdisjoint hcard hpr true w.1 w.2) z
    have hiff : ∀ z, bad (e z).1 ↔ evalP z ≠ evalQ z := by
      intro z
      have hmap : (e z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
        rfl
      rw [hmap]
      dsimp [bad, evalP, evalQ]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        center leaf₁ hc₁ pset qset hdisjoint hcard hpr
        (by omega) true
        (by simp [pset]) (by simp) (by simp [qset]) (by simp) z.1 z.2 p]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        center leaf₂ hc₂ pset qset hdisjoint hcard hpr
        (by omega) true
        (by simp [pset]) (by simp) (by simp [qset]) (by simp) z.1 z.2 q]
    have hcarrier : ∀ z,
        fixedEndpointFiberPredicate pset qset z.2 ↔
          z ∈ claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b := by
      intro z
      rcases z with ⟨x, T⟩
      simp [claim65_starPairOverlapFiber, hb, Finset.product_eq_sprod,
        fixedEndpointFiberPredicate, pset, qset]
    have hcard_eq :
        ((claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).filter bad).card =
          ((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
            (fun z => evalP z ≠ evalQ z)).card := by
      calc
        _ = ((Finset.univ : Finset
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
              (fun z => bad (e z).1)).card := by
          exact filter_card_eq_of_equiv _ _ e hcarrier
        _ = _ := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro z hz
          exact hiff z
    have hres_ne : ∃ z, evalP z ≠ evalQ z := by
      have hpos : 0 < ((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
        rw [← hcard_eq]
        exact Finset.card_pos.mpr (by simpa [bad] using hne)
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hlower := claim65_fixedEndpoint_upper_disagreement_prob_ge
      (n₁ := n₁) (n₀ := n) (M := 2 * n - 3) (r := n)
      (s := n - 2) (u := n - 1) (d := d)
      center leaf₁ center leaf₂ pset qset hdisjoint hcard
      (by omega) hpr hupperSize hs hN true p q hp hq
      (by simpa only [evalP, evalQ] using hres_ne)
    have hden :
        Fintype.card (BooleanCube n₁ × Slice (2 * n - 3) (n - 1)) =
          (claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b).card := by
      calc
        _ = Fintype.card
            {z : BooleanCube n₁ × Slice (2 * n) n //
              fixedEndpointFiberPredicate pset qset z.2} :=
          Fintype.card_congr e
        _ = _ := by
          rw [Fintype.card_subtype]
          apply congrArg Finset.card
          ext z
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
            using hcarrier z
    simpa [bad] using (show
      (1 / 2 : ℚ) ^ (2 * d) ≤
        (((claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).filter bad).card : ℚ) /
          ((claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b).card : ℚ) by
      calc
        _ ≤ (((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
            (fun z => evalP z ≠ evalQ z)).card : ℚ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 1)) : ℚ) := by
          simpa only [evalP, evalQ] using hlower
        _ = _ := by rw [hcard_eq, hden])

/-- Claim 6.5 for a star pair: if `f` is `delta`-close, with `0 ≤ delta ≤ 2^{-(2d+6)}`, to the lifts
of the degree-`d` polynomials `p` and `q` on the mismatch fibers of `{center, leaf₁}` and
`{center, leaf₂}`, then the two lifts agree on every point of the overlap fiber. -/
lemma claim65_starPair_agreement
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3)
    (center leaf₁ leaf₂ : Fin (2 * n))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂) (b : Fin 2) (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) center leaf₂).card) :
    (claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b).filter
      (fun z : BooleanCube n₁ × Slice (2 * n) n =>
        claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z ≠
          claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z) = ∅ := by
  classical
  let E := claim65_starPairOverlapFiber (n₁ := n₁) center leaf₁ leaf₂ b
  let q₁ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift center leaf₁ hc₁ (by omega) p z
  let q₂ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift center leaf₂ hc₂ (by omega) q z
  have hE : 0 < E.card := by
    dsimp [E]
    rw [claim65_starPairOverlapFiber_card
      hn center leaf₁ leaf₂ hc₁ hc₂ h₁₂ b]
    have hchoose : 0 < (2 * n - 3).choose (n - 1) :=
      Nat.choose_pos (by omega)
    positivity
  have hupperEight :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        8 * delta * (E.card : ℝ) := by
    dsimp [E]
    exact claim65_starPair_overlap_disagreement_card_le
      hn center leaf₁ leaf₂ hc₁ hc₂ h₁₂ b delta f q₁ q₂
      (by simpa [q₁] using hbad₁)
      (by simpa [q₂] using hbad₂)
      hdelta_nonneg
  have hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ) := by
    calc
      _ ≤ 8 * delta * (E.card : ℝ) := hupperEight
      _ ≤ 16 * delta * (E.card : ℝ) := by
        have hcard_nonneg : (0 : ℝ) ≤ E.card := by positivity
        nlinarith
  have hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ) := by
    intro hbad
    have hbad' :
        (claim65_starPairOverlapFiber
          (n₁ := n₁) center leaf₁ leaf₂ b).filter
          (fun z => q₁ z ≠ q₂ z) |>.Nonempty := by
      simpa [E] using hbad
    have hrat := claim65_starPair_disagreement_prob_ge
      hn hN center leaf₁ leaf₂ hc₁ hc₂ h₁₂ b p q hp hq
      (by simpa [q₁, q₂] using hbad')
    have hrat' :
        ((1 / 2 : ℚ) : ℝ) ^ (2 * d) ≤
          ((((claim65_starPairOverlapFiber
            (n₁ := n₁) center leaf₁ leaf₂ b).filter
            (fun z => q₁ z ≠ q₂ z)).card : ℚ) /
            ((claim65_starPairOverlapFiber
              (n₁ := n₁) center leaf₁ leaf₂ b).card : ℚ) : ℝ) := by
      exact_mod_cast hrat
    norm_num at hrat'
    simpa [E] using hrat'
  have hexact := claim65_exact_agreement_of_card_upper_and_distance_lower
    E q₁ q₂ d delta hE hdelta hupper hlower
  simpa [E, q₁, q₂] using hexact

end

end Slice.LowDegreeTest
