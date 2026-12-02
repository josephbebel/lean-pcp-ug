import Slice.BKM.Gap.EdgeWord
import Slice.BKM.Gap.FillCount

/-!
# The `k`-draws model (Section 6, step 2)

Section 6 of the notes on the Braverman–Khot–Minzer (BKM) balanced multislice (see
`Slice.BKM.Gap.Basic`) evaluates `⟨f, T g⟩` for `J`-juntas `f, g` with `|J| = k`
as an expectation over `k` draws *without replacement* from the balanced population of six
ordered colour pairs, `n` tokens of each.  This file builds that model from two inputs:

* `Slice.BKM.Gap.EdgeWord`: an edge of the BKM graph *is* a balanced word over the six ordered
  pairs;
* `Slice.BKM.Gap.FillCount`: prescribing letters at coordinates of such a word costs exactly the
  falling factorial of the population, and conditioning on the letters at a set `W` of
  coordinates replaces the population by the residual one.

Here an *exposure* is a word `u : Fin (6n) → Fin 3 × Fin 3` whose letters on a coordinate set `W`
are prescribed; the edge words realizing it are those agreeing with `u` on `W`.  The dictionary is
`edgeWords n = fills (Fin (6*n)) (pairProfile n)`: the set of BKM edges is a set of fillings, so
the `FillCount` counting lemmas apply directly.  The main results are the two-coordinate
conditional law `edgeWord_two_point` and its colour marginals `edgeWord_pairX_count`,
`edgeWord_pairY_count`, together with the fact that the fibres of the endpoint projections over
an exposure have constant size (`card_fiber_left_eq`, `card_fiber_right_eq`).
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- The balanced population of ordered colour pairs: `n` tokens of each off-diagonal pair and
none of the diagonal ones. -/
def pairProfile (n : ℕ) : Fin 3 × Fin 3 → ℕ := fun p => if p.1 = p.2 then 0 else n

/-- The set of BKM edges, presented as a set of fillings. -/
def edgeWords (n : ℕ) : Finset (Fin (6 * n) → Fin 3 × Fin 3) :=
  fills (Fin (6 * n)) (pairProfile n)

lemma sum_pairProfile (n : ℕ) : ∑ p : Fin 3 × Fin 3, pairProfile n p = 6 * n := by
  classical
  simp [pairProfile, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

@[simp] lemma pairProfile_diag (n : ℕ) (a : Fin 3) : pairProfile n (a, a) = 0 := by
  simp [pairProfile]

lemma pairProfile_offDiag (n : ℕ) {a b : Fin 3} (h : a ≠ b) : pairProfile n (a, b) = n := by
  simp [pairProfile, h]

lemma mem_edgeWords_iff {n : ℕ} {π : Fin (6 * n) → Fin 3 × Fin 3} :
    π ∈ edgeWords n ↔
      (∀ i, (π i).1 ≠ (π i).2) ∧
        ∀ a b : Fin 3, a ≠ b →
          (Finset.univ.filter (fun i => π i = (a, b))).card = n := by
  classical
  rw [edgeWords, mem_fills]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun a b hab => ?_⟩
    · have hzero : profile π ((π i).1, (π i).1) = 0 := by
        rw [h ((π i).1, (π i).1), pairProfile_diag]
      have hmem : i ∈ Finset.univ.filter (fun j => π j = ((π i).1, (π i).1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Prod.ext rfl hi.symm
      have : 0 < profile π ((π i).1, (π i).1) := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have h1 : profile π (a, b) = n := by rw [h (a, b), pairProfile_offDiag n hab]
      exact h1
  · rintro ⟨hne, hcnt⟩ p
    rcases p with ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      rw [pairProfile_diag]
      show (Finset.univ.filter (fun i => π i = (a, a))).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hne i (by rw [hi])
    · rw [pairProfile_offDiag n hab]
      exact hcnt a b hab

/-- Membership in `edgeWords` is the defining predicate of the `EdgeWord` subtype. -/
lemma mem_edgeWords_iff_edgeWordPred {n : ℕ} (π : Fin (6 * n) → Fin 3 × Fin 3) :
    π ∈ edgeWords n ↔
      ((∀ i, (π i).1 ≠ (π i).2) ∧
        ∀ a b : Fin 3, a ≠ b →
          (Finset.univ.filter (fun i => π i = (a, b))).card = n) :=
  mem_edgeWords_iff

lemma sum_edgeWords_eq_sum_subtype {n : ℕ} (F : (Fin (6 * n) → Fin 3 × Fin 3) → ℝ) :
    ∑ π ∈ edgeWords n, F π = ∑ π : EdgeWord n, F π.1 :=
  Finset.sum_subtype _ (fun π => mem_edgeWords_iff_edgeWordPred π) F

/-! ### The edge sum -/

/-- **The edge sum as a sum over balanced words.**  Both sides run over ordered BKM edges. -/
lemma sum_neighbors_eq_sum_edgeWords {n : ℕ} (F : MultiSlice n → MultiSlice n → ℝ) :
    ∑ x : MultiSlice n, ∑ y ∈ neighbors n x, F x y
      = ∑ π : EdgeWord n, F π.left π.right := by
  classical
  have h1 : ∑ x : MultiSlice n, ∑ y ∈ neighbors n x, F x y
      = ∑ e ∈ (Finset.univ : Finset (MultiSlice n × MultiSlice n)).filter
          (fun e => IsBKMEdge n e.1.1 e.2.1), F e.1 e.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [neighbors, Finset.sum_filter]
  have h2 : ∑ e ∈ (Finset.univ : Finset (MultiSlice n × MultiSlice n)).filter
      (fun e => IsBKMEdge n e.1.1 e.2.1), F e.1 e.2
      = ∑ e : {e : MultiSlice n × MultiSlice n // IsBKMEdge n e.1.1 e.2.1}, F e.1.1 e.1.2 :=
    Finset.sum_subtype _ (fun e => by simp) _
  rw [h1, h2]
  exact Fintype.sum_equiv (edgeWordEquiv n) _ _ (fun e => rfl)

/-! ### The joint weight of Section 5 is a falling factorial

The `FillCount` lemmas produce the weight `M p₁ · (M - e_{p₁}) p₂` for two draws without
replacement.  Section 5's `jointWeight` is the same number, counted in its token model; this
section identifies the two. -/

/-- The tokens of a prescribed ordered type. -/
def tokensOfType (M : PopMap) (a b : Fin 3) : Finset (Token M) :=
  Finset.univ.filter (fun t => t.1 = a ∧ t.2.1 = b)

lemma mem_tokensOfType {M : PopMap} {a b : Fin 3} {t : Token M} :
    t ∈ tokensOfType M a b ↔ t.1 = a ∧ t.2.1 = b := by
  rw [tokensOfType, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma card_tokensOfType (M : PopMap) (a b : Fin 3) :
    (tokensOfType M a b).card = M a b := by
  classical
  rw [← Fintype.card_fin (M a b), ← Finset.card_univ]
  refine (Finset.card_nbij (i := fun k : Fin (M a b) => (⟨a, b, k⟩ : Token M)) ?_ ?_ ?_).symm
  · intro k _
    exact Finset.mem_coe.mpr (mem_tokensOfType.mpr ⟨rfl, rfl⟩)
  · intro k _ k' _ hk
    simpa using hk
  · intro t ht
    obtain ⟨ha, hb⟩ := mem_tokensOfType.mp (Finset.mem_coe.mp ht)
    subst ha
    subst hb
    exact ⟨t.2.2, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩

lemma mem_tokenPairs {M : PopMap} {p : Token M × Token M} :
    p ∈ tokenPairs M ↔
      p.1 ≠ p.2 ∧ xColor p.1 ≠ yColor p.1 ∧ xColor p.2 ≠ yColor p.2 := by
  classical
  simp [tokenPairs]

/-- **The joint weight of two draws.**  Section 5's `jointWeight` is the falling factorial of the
population, exactly the weight produced by `fillCount_key_two`. -/
lemma jointWeight_eq_falling (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    jointWeight M a1 a2 b1 b2
      = M a1 b1 * M a2 b2 - (if a1 = a2 ∧ b1 = b2 then M a1 b1 else 0) := by
  classical
  set T1 := tokensOfType M a1 b1 with hT1
  set T2 := tokensOfType M a2 b2 with hT2
  have hset : ((tokenPairs M).filter
      (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2 ∧ yColor p.1 = b1 ∧ yColor p.2 = b2))
      = ((T1 ×ˢ T2).filter (fun p => p.1 ≠ p.2)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, mem_tokenPairs, Finset.mem_product, hT1, hT2,
      mem_tokensOfType, mem_tokensOfType]
    constructor
    · rintro ⟨⟨hne, _, _⟩, hx1, hx2, hy1, hy2⟩
      exact ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hne⟩
    · rintro ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hne⟩
      refine ⟨⟨hne, ?_, ?_⟩, hx1, hx2, hy1, hy2⟩
      · show xColor p.1 ≠ yColor p.1
        rw [show xColor p.1 = a1 from hx1, show yColor p.1 = b1 from hy1]
        exact h1
      · show xColor p.2 ≠ yColor p.2
        rw [show xColor p.2 = a2 from hx2, show yColor p.2 = b2 from hy2]
        exact h2
  have hdiag : ((T1 ×ˢ T2).filter (fun p => p.1 = p.2)).card = (T1 ∩ T2).card := by
    refine Finset.card_nbij' (fun p => p.1) (fun t => (t, t)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_coe, Finset.mem_inter]
      exact ⟨hp.1.1, by rw [hp.2]; exact hp.1.2⟩
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_inter] at ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ht.1, ht.2⟩, ?_⟩
      simp
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2
    · intro t _
      rfl
  have hinter : (T1 ∩ T2).card = (if a1 = a2 ∧ b1 = b2 then M a1 b1 else 0) := by
    by_cases hab : a1 = a2 ∧ b1 = b2
    · obtain ⟨ha, hb⟩ := hab
      subst ha; subst hb
      rw [ite_eq_left ⟨rfl, rfl⟩, hT1, hT2, Finset.inter_self, card_tokensOfType]
    · rw [ite_eq_right hab, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Finset.mem_inter, hT1, hT2, mem_tokensOfType, mem_tokensOfType] at ht
      exact hab ⟨by rw [← ht.1.1, ← ht.2.1], by rw [← ht.1.2, ← ht.2.2]⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := T1 ×ˢ T2) (p := fun p => p.1 = p.2)
  rw [Finset.card_product, hT1, hT2, card_tokensOfType, card_tokensOfType, hdiag, hinter]
    at hsplit
  rw [jointWeight, hset]
  have hne : ((T1 ×ˢ T2).filter (fun p => ¬ p.1 = p.2)).card
      = ((T1 ×ˢ T2).filter (fun p => p.1 ≠ p.2)).card := rfl
  rw [hne] at hsplit
  omega

/-! ### Transfer between the subtype and the filling presentation -/

lemma card_filter_edgeWord_eq {n : ℕ} (Q : (Fin (6 * n) → Fin 3 × Fin 3) → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun π : EdgeWord n => Q π.1)).card
      = ((edgeWords n).filter Q).card := by
  classical
  refine Finset.card_bij' (fun π _ => π.1)
    (fun π hπ => (⟨π, mem_edgeWords_iff.mp (Finset.mem_of_mem_filter _ hπ)⟩ : EdgeWord n))
    ?_ ?_ ?_ ?_
  · intro π hπ
    exact Finset.mem_filter.mpr ⟨mem_edgeWords_iff.mpr π.2, (Finset.mem_filter.mp hπ).2⟩
  · intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  · intro π _
    rfl
  · intro π _
    rfl

/-! ### The residual population after an exposure -/

/-- The number of coordinates of `W` on which the exposure `u` shows the pair `p`. -/
def exposedCount {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (p : Fin 3 × Fin 3) : ℕ :=
  (W.filter (fun i => u i = p)).card

/-- The residual population of pair-types after the exposure `u` on `W`. -/
def residualProfile {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (p : Fin 3 × Fin 3) : ℕ :=
  pairProfile n p - exposedCount W u p

/-- The residual population, as a `PopMap` (the population type of Section 5). -/
def residualPop {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3) : PopMap :=
  fun a b => residualProfile W u (a, b)

lemma sum_exposedCount {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3) :
    ∑ p : Fin 3 × Fin 3, exposedCount W u p = W.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := W) (t := (Finset.univ : Finset (Fin 3 × Fin 3))) (f := u)
    (fun i _ => Finset.mem_univ _)
  exact h.symm

lemma exposedCount_le {n : ℕ} {W : Finset (Fin (6 * n))} {u π : Fin (6 * n) → Fin 3 × Fin 3}
    (hπ : π ∈ edgeWords n) (hagree : ∀ i ∈ W, π i = u i) (p : Fin 3 × Fin 3) :
    exposedCount W u p ≤ pairProfile n p := by
  classical
  have hsub : W.filter (fun i => u i = p)
      ⊆ Finset.univ.filter (fun i => π i = p) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hagree i hi.1]; exact hi.2⟩
  have := Finset.card_le_card hsub
  rw [exposedCount]
  have hprof : (Finset.univ.filter (fun i => π i = p)).card = pairProfile n p :=
    (mem_fills.mp hπ) p
  omega

lemma residualProfile_add {n : ℕ} {W : Finset (Fin (6 * n))} {u π : Fin (6 * n) → Fin 3 × Fin 3}
    (hπ : π ∈ edgeWords n) (hagree : ∀ i ∈ W, π i = u i) (p : Fin 3 × Fin 3) :
    residualProfile W u p + exposedCount W u p = pairProfile n p := by
  have := exposedCount_le hπ hagree p
  rw [residualProfile]
  omega

lemma sum_residualProfile {n : ℕ} {W : Finset (Fin (6 * n))} {u π : Fin (6 * n) → Fin 3 × Fin 3}
    (hπ : π ∈ edgeWords n) (hagree : ∀ i ∈ W, π i = u i) :
    ∑ p : Fin 3 × Fin 3, residualProfile W u p = 6 * n - W.card := by
  classical
  have hadd : ∑ p : Fin 3 × Fin 3, (residualProfile W u p + exposedCount W u p)
      = ∑ p : Fin 3 × Fin 3, pairProfile n p :=
    Finset.sum_congr rfl (fun p _ => residualProfile_add hπ hagree p)
  rw [Finset.sum_add_distrib, sum_exposedCount, sum_pairProfile] at hadd
  have hle : W.card ≤ 6 * n := by
    have : W.card ≤ Fintype.card (Fin (6 * n)) := Finset.card_le_univ W
    simpa using this
  omega

/-! ### The two-coordinate conditional law -/

/-- **The conditional law of two unexposed coordinates.**  Given the pair-types exposed on `W`,
the pair-types at two further distinct coordinates `i₁, i₂ ∉ W` are two draws without replacement
from the residual population: for off-diagonal pairs `(a₁,b₁)`, `(a₂,b₂)`, the number of edge
words realizing the exposure and these two pairs, times `(6n - |W|)(6n - |W| - 1)`, equals
Section 5's `jointWeight` of the residual population times the number realizing the exposure. -/
theorem edgeWord_two_point {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂)
    (a1 b1 a2 b2 : Fin 3) (hab1 : a1 ≠ b1) (hab2 : a2 ≠ b2) :
    (6 * n - W.card) * (6 * n - W.card - 1) *
        (Finset.univ.filter (fun π : EdgeWord n =>
          (∀ i ∈ W, π.1 i = u i) ∧ π.1 i₁ = (a1, b1) ∧ π.1 i₂ = (a2, b2))).card
      = jointWeight (residualPop W u) a1 a2 b1 b2 *
          (Finset.univ.filter (fun π : EdgeWord n => ∀ i ∈ W, π.1 i = u i)).card := by
  classical
  have hcard : Fintype.card (Fin (6 * n)) = 6 * n := by simp
  have hM : ∀ p, residualProfile W u p + (W.filter (fun a => u a = p)).card = pairProfile n p :=
    fun p => residualProfile_add hπ₀ hagree p
  have hMsum : ∑ p : Fin 3 × Fin 3, residualProfile W u p
      = Fintype.card (Fin (6 * n)) - W.card := by
    rw [hcard]
    exact sum_residualProfile hπ₀ hagree
  have hkey := fiber_two_point (α := Fin (6 * n)) (pairProfile n) (residualProfile W u)
    W u hM hMsum i₁ i₂ h₁ h₂ h12 (a1, b1) (a2, b2)
  rw [hcard] at hkey
  rw [card_filter_edgeWord_eq (n := n)
      (Q := fun π => (∀ i ∈ W, π i = u i) ∧ π i₁ = (a1, b1) ∧ π i₂ = (a2, b2)),
    card_filter_edgeWord_eq (n := n) (Q := fun π => ∀ i ∈ W, π i = u i)]
  rw [show edgeWords n = fills (Fin (6 * n)) (pairProfile n) from rfl]
  have hjw : jointWeight (residualPop W u) a1 a2 b1 b2
      = residualProfile W u (a1, b1) *
          Function.update (residualProfile W u) (a1, b1)
            (residualProfile W u (a1, b1) - 1) (a2, b2) := by
    rw [jointWeight_eq_falling _ a1 a2 b1 b2 hab1 hab2]
    have hres : ∀ a b : Fin 3, residualPop W u a b = residualProfile W u (a, b) := fun _ _ => rfl
    rw [hres, hres]
    by_cases hsame : (a2, b2) = ((a1, b1) : Fin 3 × Fin 3)
    · rw [hsame, Function.update_self]
      have h1 : (a1 = a2 ∧ b1 = b2) := by
        constructor
        · exact (congrArg Prod.fst hsame).symm
        · exact (congrArg Prod.snd hsame).symm
      rw [ite_eq_left h1, Nat.mul_sub, Nat.mul_one]
    · rw [Function.update_of_ne hsame]
      have h1 : ¬ (a1 = a2 ∧ b1 = b2) := by
        intro hcon
        exact hsame (by rw [← hcon.1, ← hcon.2])
      rw [ite_eq_right h1]
      simp
  rw [hjw]
  convert hkey using 3 <;>
    · ext π
      simp only [Finset.mem_filter]

/-! ### The exposure fibres of the left projection

Conditioned on an exposure `u` on `W`, the number of edge words with a prescribed left endpoint
`x` does not depend on `x`, as long as `x` is compatible with `u`.  The proof uses the `S_N`
symmetry through `exists_perm_fixing_of_agree_on`: two compatible endpoints agree on `W`, hence
differ by a permutation fixing `W` pointwise, and that permutation transports one fibre onto the
other. -/

/-- The coordinate action on edge words. -/
def edgeWordAct {n : ℕ} (σ : Equiv.Perm (Fin (6 * n))) (π : EdgeWord n) : EdgeWord n :=
  ⟨fun i => π.1 (σ.symm i), by
    have h : (fun i => π.1 (σ.symm i)) ∈ edgeWords n := by
      rw [edgeWords, mem_fills]
      intro p
      rw [profile_comp_equiv σ.symm π.1 p]
      exact (mem_fills.mp (mem_edgeWords_iff.mpr π.2)) p
    exact mem_edgeWords_iff.mp h⟩

lemma edgeWordAct_left {n : ℕ} (σ : Equiv.Perm (Fin (6 * n))) (π : EdgeWord n) :
    (edgeWordAct σ π).left = coordAct n σ π.left := rfl

lemma edgeWordAct_right {n : ℕ} (σ : Equiv.Perm (Fin (6 * n))) (π : EdgeWord n) :
    (edgeWordAct σ π).right = coordAct n σ π.right := rfl

lemma edgeWordAct_apply {n : ℕ} (σ : Equiv.Perm (Fin (6 * n))) (π : EdgeWord n)
    (i : Fin (6 * n)) : (edgeWordAct σ π).1 i = π.1 (σ.symm i) := rfl

lemma edgeWordAct_symm_cancel {n : ℕ} (σ : Equiv.Perm (Fin (6 * n))) (π : EdgeWord n) :
    edgeWordAct σ.symm (edgeWordAct σ π) = π := by
  apply Subtype.ext
  funext i
  show π.1 (σ.symm (σ.symm.symm i)) = π.1 i
  rw [Equiv.symm_symm, Equiv.symm_apply_apply]

/-- **The fibres of the left projection over an exposure all have the same size**: two left
endpoints `x`, `x'` that agree on `W` have equally many edge words realizing `u` on `W` above
them. -/
lemma card_fiber_left_eq {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (x x' : MultiSlice n) (hxx : ∀ i ∈ W, x.1 i = x'.1 i) :
    (Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.left = x)).card
      = (Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.left = x')).card := by
  classical
  obtain ⟨σ, hσW, hσx⟩ := exists_perm_fixing_of_agree_on n W x x' hxx
  have hsymm : ∀ i ∈ W, σ.symm i = i := by
    intro i hi
    have := hσW i hi
    exact (Equiv.symm_apply_eq σ).mpr this.symm
  have hsymm' : ∀ i ∈ W, σ.symm.symm i = i := by
    intro i hi
    rw [Equiv.symm_symm]
    exact hσW i hi
  have hx : coordAct n σ.symm x' = x := by
    rw [← hσx]
    have h := coordAct_symm_cancel n σ.symm x
    rw [Equiv.symm_symm] at h
    exact h
  refine Finset.card_nbij' (fun π => edgeWordAct σ π) (fun π => edgeWordAct σ.symm π) ?_ ?_ ?_ ?_
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro i hi
      rw [edgeWordAct_apply, hsymm i hi]
      exact hπ'.1 i hi
    · rw [edgeWordAct_left, hπ'.2, hσx]
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro i hi
      rw [edgeWordAct_apply, hsymm' i hi]
      exact hπ'.1 i hi
    · rw [edgeWordAct_left, hπ'.2, hx]
  · intro π _
    exact edgeWordAct_symm_cancel σ π
  · intro π _
    have := edgeWordAct_symm_cancel σ.symm π
    rw [Equiv.symm_symm] at this
    exact this

/-- The number of edge words with exposure `u` on `W` and left endpoint `x`. -/
def fiberCard {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (x : MultiSlice n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.left = x)).card

lemma fiberCard_eq_of_agree {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (x x' : MultiSlice n) (hxx : ∀ i ∈ W, x.1 i = x'.1 i) :
    fiberCard W u x = fiberCard W u x' := by
  classical
  exact card_fiber_left_eq W u x x' hxx

/-- A left endpoint incompatible with the exposure has an empty fibre. -/
lemma fiberCard_eq_zero {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (x : MultiSlice n)
    (hx : ∃ i ∈ W, x.1 i ≠ (u i).1) : fiberCard W u x = 0 := by
  classical
  obtain ⟨i, hiW, hi⟩ := hx
  rw [fiberCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  obtain ⟨hagree, hleft⟩ := (Finset.mem_filter.mp hπ).2
  apply hi
  rw [← hleft]
  show (π.1 i).1 = (u i).1
  rw [hagree i hiW]

/-- **Grouping edge words by their left endpoint.**  A sum of `f(left endpoint)` over the edge
words realizing `u` on `W` with left endpoint in `P` equals `∑_{x ∈ P} fiberCard W u x · f x`. -/
lemma sum_edgeWord_left_eq {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (P : MultiSlice n → Prop) [DecidablePred P]
    (f : MultiSlice n → ℝ) :
    ∑ π ∈ Finset.univ.filter
        (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ P π.left), f π.left
      = ∑ x ∈ Finset.univ.filter P, (fiberCard W u x : ℝ) * f x := by
  classical
  set s : Finset (EdgeWord n) :=
    Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ P π.left) with hs
  have hmaps : ∀ π ∈ s, π.left ∈ Finset.univ.filter P := by
    intro π hπ
    rw [hs, Finset.mem_filter] at hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ.filter P)
    (g := fun π : EdgeWord n => π.left) (f := fun π : EdgeWord n => f π.left) hmaps
  rw [← hfib]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hPx : P x := (Finset.mem_filter.mp hx).2
  have hinner : s.filter (fun π : EdgeWord n => π.left = x)
      = Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.left = x) := by
    ext π
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact hPx⟩, h3⟩
  rw [hinner]
  have hconst : ∀ π ∈ Finset.univ.filter
      (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.left = x), f π.left = f x := by
    intro π hπ
    rw [(Finset.mem_filter.mp hπ).2.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-! ### The colour-marginal count

Summing the two-coordinate conditional law over the second colours turns `jointWeight` into
Section 5's `X`-marginal weight `pairWeightX`. -/

lemma jointWeight_eq_zero_of_diag (M : PopMap) (a1 a2 b1 b2 : Fin 3) (h : a1 = b1 ∨ a2 = b2) :
    jointWeight M a1 a2 b1 b2 = 0 := by
  classical
  rw [jointWeight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hpair, hx1, hx2, hy1, hy2⟩ := Finset.mem_filter.mp hp
  have h' := mem_tokenPairs.mp hpair
  rcases h with h | h
  · exact h'.2.1 (by rw [hx1, hy1, h])
  · exact h'.2.2 (by rw [hx2, hy2, h])

/-- The number of edge words realizing an exposure. -/
def fiberCount {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n => ∀ i ∈ W, π.1 i = u i)).card

/-- The number of edge words realizing an exposure and two prescribed pair-types. -/
def fiberCountPair {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (p₁ p₂ : Fin 3 × Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n =>
    (∀ i ∈ W, π.1 i = u i) ∧ π.1 i₁ = p₁ ∧ π.1 i₂ = p₂)).card

/-- The number of edge words realizing an exposure and two prescribed *left* colours. -/
def fiberCountX {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (a1 a2 : Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n =>
    (∀ i ∈ W, π.1 i = u i) ∧ (π.1 i₁).1 = a1 ∧ (π.1 i₂).1 = a2)).card

lemma fiberCountPair_eq_zero_of_diag {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (p₁ p₂ : Fin 3 × Fin 3)
    (h : p₁.1 = p₁.2 ∨ p₂.1 = p₂.2) : fiberCountPair W u i₁ i₂ p₁ p₂ = 0 := by
  classical
  rw [fiberCountPair, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  obtain ⟨_, hv₁, hv₂⟩ := (Finset.mem_filter.mp hπ).2
  rcases h with h | h
  · exact π.2.1 i₁ (by rw [hv₁]; exact h)
  · exact π.2.1 i₂ (by rw [hv₂]; exact h)

/-- **The conditional law, without the off-diagonal hypotheses.**  The identity of
`edgeWord_two_point` for all colours, with both sides zero when a prescribed pair is diagonal. -/
theorem edgeWord_two_point_all {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (a1 b1 a2 b2 : Fin 3) :
    (6 * n - W.card) * (6 * n - W.card - 1) * fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2)
      = jointWeight (residualPop W u) a1 a2 b1 b2 * fiberCount W u := by
  classical
  by_cases hab1 : a1 = b1
  · rw [fiberCountPair_eq_zero_of_diag W u i₁ i₂ (a1, b1) (a2, b2) (Or.inl hab1),
      jointWeight_eq_zero_of_diag _ _ _ _ _ (Or.inl hab1)]
    ring
  · by_cases hab2 : a2 = b2
    · rw [fiberCountPair_eq_zero_of_diag W u i₁ i₂ (a1, b1) (a2, b2) (Or.inr hab2),
        jointWeight_eq_zero_of_diag _ _ _ _ _ (Or.inr hab2)]
      ring
    · exact edgeWord_two_point W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 b1 a2 b2 hab1 hab2

lemma fiberCountX_eq_sum {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (a1 a2 : Fin 3) :
    fiberCountX W u i₁ i₂ a1 a2
      = ∑ b1 : Fin 3, ∑ b2 : Fin 3, fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) := by
  classical
  rw [fiberCountX]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun π : EdgeWord n =>
      (∀ i ∈ W, π.1 i = u i) ∧ (π.1 i₁).1 = a1 ∧ (π.1 i₂).1 = a2))
    (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
    (f := fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2)) (fun π _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => ?_))
  rw [fiberCountPair]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hW, hx1, hx2⟩, hy1, hy2⟩
    exact ⟨hW, Prod.ext hx1 hy1, Prod.ext hx2 hy2⟩
  · rintro ⟨hW, hv1, hv2⟩
    refine ⟨⟨hW, by rw [hv1], by rw [hv2]⟩, by rw [hv1], by rw [hv2]⟩

/-- **The `X`-marginal count.**  Conditioned on the exposure, the left colours at two further
distinct coordinates outside `W` are distributed as Section 5's `pairWeightX` of the residual
population:
`(6n - |W|)(6n - |W| - 1) · fiberCountX = pairWeightX (residualPop W u) a₁ a₂ · fiberCount`. -/
theorem edgeWord_pairX_count {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (a1 a2 : Fin 3) :
    (6 * n - W.card) * (6 * n - W.card - 1) * fiberCountX W u i₁ i₂ a1 a2
      = pairWeightX (residualPop W u) a1 a2 * fiberCount W u := by
  classical
  rw [fiberCountX_eq_sum, pairWeightX, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b2 _ => ?_)
  exact edgeWord_two_point_all W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 b1 a2 b2

/-- The number of edge words realizing an exposure and two prescribed *right* colours. -/
def fiberCountY {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (b1 b2 : Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n =>
    (∀ i ∈ W, π.1 i = u i) ∧ (π.1 i₁).2 = b1 ∧ (π.1 i₂).2 = b2)).card

lemma fiberCountY_eq_sum {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (b1 b2 : Fin 3) :
    fiberCountY W u i₁ i₂ b1 b2
      = ∑ a1 : Fin 3, ∑ a2 : Fin 3, fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) := by
  classical
  rw [fiberCountY]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun π : EdgeWord n =>
      (∀ i ∈ W, π.1 i = u i) ∧ (π.1 i₁).2 = b1 ∧ (π.1 i₂).2 = b2))
    (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
    (f := fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1)) (fun π _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
  rw [fiberCountPair]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hW, hy1, hy2⟩, hx1, hx2⟩
    exact ⟨hW, Prod.ext hx1 hy1, Prod.ext hx2 hy2⟩
  · rintro ⟨hW, hv1, hv2⟩
    refine ⟨⟨hW, by rw [hv1], by rw [hv2]⟩, by rw [hv1], by rw [hv2]⟩

/-- **The `Y`-marginal count.**  The right-colour analogue of `edgeWord_pairX_count`:
`(6n - |W|)(6n - |W| - 1) · fiberCountY = pairWeightY (residualPop W u) b₁ b₂ · fiberCount`. -/
theorem edgeWord_pairY_count {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (b1 b2 : Fin 3) :
    (6 * n - W.card) * (6 * n - W.card - 1) * fiberCountY W u i₁ i₂ b1 b2
      = pairWeightY (residualPop W u) b1 b2 * fiberCount W u := by
  classical
  rw [fiberCountY_eq_sum, pairWeightY, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a1 _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a2 _ => ?_)
  exact edgeWord_two_point_all W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 b1 a2 b2

/-! ### The right projection

The right-endpoint versions of the left-projection statements; the proofs are the left-hand ones
with `edgeWordAct_right` in place of `edgeWordAct_left`. -/

lemma card_fiber_right_eq {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (y y' : MultiSlice n) (hyy : ∀ i ∈ W, y.1 i = y'.1 i) :
    (Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.right = y)).card
      = (Finset.univ.filter
          (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.right = y')).card := by
  classical
  obtain ⟨σ, hσW, hσy⟩ := exists_perm_fixing_of_agree_on n W y y' hyy
  have hsymm : ∀ i ∈ W, σ.symm i = i := by
    intro i hi
    have := hσW i hi
    exact (Equiv.symm_apply_eq σ).mpr this.symm
  have hsymm' : ∀ i ∈ W, σ.symm.symm i = i := by
    intro i hi
    rw [Equiv.symm_symm]
    exact hσW i hi
  have hy : coordAct n σ.symm y' = y := by
    rw [← hσy]
    have h := coordAct_symm_cancel n σ.symm y
    rw [Equiv.symm_symm] at h
    exact h
  refine Finset.card_nbij' (fun π => edgeWordAct σ π) (fun π => edgeWordAct σ.symm π) ?_ ?_ ?_ ?_
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro i hi
      rw [edgeWordAct_apply, hsymm i hi]
      exact hπ'.1 i hi
    · rw [edgeWordAct_right, hπ'.2, hσy]
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro i hi
      rw [edgeWordAct_apply, hsymm' i hi]
      exact hπ'.1 i hi
    · rw [edgeWordAct_right, hπ'.2, hy]
  · intro π _
    exact edgeWordAct_symm_cancel σ π
  · intro π _
    have := edgeWordAct_symm_cancel σ.symm π
    rw [Equiv.symm_symm] at this
    exact this

/-- The number of edge words with exposure `u` on `W` and right endpoint `y`. -/
def fiberCardR {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (y : MultiSlice n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.right = y)).card

lemma fiberCardR_eq_of_agree {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (y y' : MultiSlice n) (hyy : ∀ i ∈ W, y.1 i = y'.1 i) :
    fiberCardR W u y = fiberCardR W u y' := by
  classical
  exact card_fiber_right_eq W u y y' hyy

lemma fiberCardR_eq_zero {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (y : MultiSlice n)
    (hy : ∃ i ∈ W, y.1 i ≠ (u i).2) : fiberCardR W u y = 0 := by
  classical
  obtain ⟨i, hiW, hi⟩ := hy
  rw [fiberCardR, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  obtain ⟨hagree, hright⟩ := (Finset.mem_filter.mp hπ).2
  apply hi
  rw [← hright]
  show (π.1 i).2 = (u i).2
  rw [hagree i hiW]

/-- **Grouping edge words by their right endpoint.** -/
lemma sum_edgeWord_right_eq {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (P : MultiSlice n → Prop) [DecidablePred P]
    (f : MultiSlice n → ℝ) :
    ∑ π ∈ Finset.univ.filter
        (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ P π.right), f π.right
      = ∑ y ∈ Finset.univ.filter P, (fiberCardR W u y : ℝ) * f y := by
  classical
  set s : Finset (EdgeWord n) :=
    Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ P π.right) with hs
  have hmaps : ∀ π ∈ s, π.right ∈ Finset.univ.filter P := by
    intro π hπ
    rw [hs, Finset.mem_filter] at hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ.filter P)
    (g := fun π : EdgeWord n => π.right) (f := fun π : EdgeWord n => f π.right) hmaps
  rw [← hfib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have hPy : P y := (Finset.mem_filter.mp hy).2
  have hinner : s.filter (fun π : EdgeWord n => π.right = y)
      = Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.right = y) := by
    ext π
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact hPy⟩, h3⟩
  rw [hinner]
  have hconst : ∀ π ∈ Finset.univ.filter
      (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ π.right = y), f π.right = f y := by
    intro π hπ
    rw [(Finset.mem_filter.mp hπ).2.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

end Slice.BKM.Gap
