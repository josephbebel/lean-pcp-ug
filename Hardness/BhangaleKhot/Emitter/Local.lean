import Grassmann.Subspace.LocalFun

/-!
# Local linear algebra for the folded-game emitter

The folded-game emitter (`Hardness.BhangaleKhot.Emitter.Defs`) never manipulates subspaces of the
global space `F₂ⁿ`.  Every quantity it emits is a function of a **constant-size local
configuration**: the codes of a few subspaces of `F₂^{3k}` and the *equality pattern* of a few
lists of variable indices.  This file supplies the dictionary between the two worlds.

* `emb μ : F₂^d → F₂^ι` places the coordinates of a local vector on the variables `μ t`;
* `pull ν : F₂^ι → F₂^N` reads a global vector at the variables `ν s`;
* `pull ν ∘ emb μ` is `patMap` of the equality pattern `[μ t = ν s]` (`pull_comp_emb`), so it only
  depends on which indices coincide, not on the indices themselves;
* `pull ν` is injective on the vectors supported on `range ν` (`suppSub`), so equalities,
  inclusions and meets of such subspaces can be decided after pulling back
  (`le_of_map_le`, `eq_of_map_eq`, `map_inf_eq`).

The second half is the bit-level fact behind `XorPairShape`: labels are numbered by
`finFunctionFinEquiv`, under which `xor` of numbers is addition of coordinate vectors
(`lv_xor`), so an affine map `σ ↦ Mσ + ρ` with a one-dimensional kernel has fibres `{σ, σ ⊕ τ}`
(`affine_fibre`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE


open scoped BigOperators
open Boolean

/-! ## Embedding and pulling back -/

section EmbPull

variable {ι : Type*} [DecidableEq ι]

/-- Place a local vector on the variables `μ t`. -/
def emb {d : ℕ} (μ : Fin d → ι) : (Fin d → F2) →ₗ[F2] (ι → F2) where
  toFun x i := ∑ t, if μ t = i then x t else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp

theorem emb_apply {d : ℕ} (μ : Fin d → ι) (x : Fin d → F2) (i : ι) :
    emb μ x i = ∑ t, if μ t = i then x t else 0 := rfl

theorem emb_apply_self {d : ℕ} {μ : Fin d → ι} (hμ : Function.Injective μ)
    (x : Fin d → F2) (t : Fin d) : emb μ x (μ t) = x t := by
  rw [emb_apply, Finset.sum_eq_single t]
  · simp
  · intro t' _ hne
    rw [if_neg]
    exact fun h => hne (hμ h)
  · simp

theorem emb_apply_of_forall_ne {d : ℕ} {μ : Fin d → ι} (x : Fin d → F2) {i : ι}
    (h : ∀ t, μ t ≠ i) : emb μ x i = 0 := by
  rw [emb_apply]
  exact Finset.sum_eq_zero fun t _ => by rw [if_neg (h t)]

theorem emb_injective {d : ℕ} {μ : Fin d → ι} (hμ : Function.Injective μ) :
    Function.Injective (emb μ) := by
  intro x y h
  funext t
  have := congrFun h (μ t)
  rwa [emb_apply_self hμ, emb_apply_self hμ] at this

/-- Read a global vector at the variables `ν s`. -/
def pull {N : ℕ} (ν : Fin N → ι) : (ι → F2) →ₗ[F2] (Fin N → F2) :=
  LinearMap.funLeft F2 F2 ν

@[simp] theorem pull_apply {N : ℕ} (ν : Fin N → ι) (v : ι → F2) (s : Fin N) :
    pull ν v s = v (ν s) := rfl

/-- The linear map of an incidence pattern: `(patMap P x) s = Σ_{t, P s t} x t`. -/
def patMap {N d : ℕ} (P : Fin N → Fin d → Bool) : (Fin d → F2) →ₗ[F2] (Fin N → F2) where
  toFun x s := ∑ t, if P s t then x t else 0
  map_add' x y := by
    funext s
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp
  map_smul' c x := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp

theorem patMap_apply {N d : ℕ} (P : Fin N → Fin d → Bool) (x : Fin d → F2) (s : Fin N) :
    patMap P x s = ∑ t, if P s t then x t else 0 := rfl

/-- **Pulling back an embedded vector only sees the equality pattern.** -/
theorem pull_comp_emb {N d : ℕ} (ν : Fin N → ι) (μ : Fin d → ι) :
    (pull ν).comp (emb μ) = patMap (fun s t => decide (μ t = ν s)) := by
  ext x s
  simp [patMap_apply, emb_apply]

theorem pull_emb {N d : ℕ} (ν : Fin N → ι) (μ : Fin d → ι) (x : Fin d → F2) :
    pull ν (emb μ x) = patMap (fun s t => decide (μ t = ν s)) x := by
  rw [← pull_comp_emb]
  rfl

theorem map_pull_map_emb {N d : ℕ} (ν : Fin N → ι) (μ : Fin d → ι)
    (W : Submodule F2 (Fin d → F2)) :
    (W.map (emb μ)).map (pull ν) = W.map (patMap fun s t => decide (μ t = ν s)) := by
  rw [← Submodule.map_comp, pull_comp_emb]

/-- The vectors supported on the variables `ν s`. -/
def suppSub {N : ℕ} (ν : Fin N → ι) : Submodule F2 (ι → F2) where
  carrier := {v | ∀ i, (∀ s, ν s ≠ i) → v i = 0}
  add_mem' {v w} hv hw i hi := by simp [hv i hi, hw i hi]
  zero_mem' i _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

theorem mem_suppSub {N : ℕ} {ν : Fin N → ι} {v : ι → F2} :
    v ∈ suppSub ν ↔ ∀ i, (∀ s, ν s ≠ i) → v i = 0 := Iff.rfl

theorem emb_mem_suppSub {N d : ℕ} {ν : Fin N → ι} {μ : Fin d → ι}
    (h : ∀ t, ∃ s, ν s = μ t) (x : Fin d → F2) : emb μ x ∈ suppSub ν := by
  intro i hi
  refine emb_apply_of_forall_ne x fun t ht => ?_
  obtain ⟨s, hs⟩ := h t
  exact hi s (hs.trans ht)

theorem map_emb_le_suppSub {N d : ℕ} {ν : Fin N → ι} {μ : Fin d → ι}
    (h : ∀ t, ∃ s, ν s = μ t) (W : Submodule F2 (Fin d → F2)) :
    W.map (emb μ) ≤ suppSub ν := by
  rintro _ ⟨x, -, rfl⟩
  exact emb_mem_suppSub h x

/-- `pull ν` kills no nonzero vector supported on `range ν`. -/
theorem eq_zero_of_pull_eq_zero {N : ℕ} {ν : Fin N → ι} {v : ι → F2} (hv : v ∈ suppSub ν)
    (h : pull ν v = 0) : v = 0 := by
  funext i
  by_cases hi : ∃ s, ν s = i
  · obtain ⟨s, rfl⟩ := hi
    exact congrFun h s
  · push Not at hi
    exact hv i hi

theorem pull_injOn {N : ℕ} {ν : Fin N → ι} {v w : ι → F2} (hv : v ∈ suppSub ν)
    (hw : w ∈ suppSub ν) (h : pull ν v = pull ν w) : v = w := by
  have : v - w = 0 :=
    eq_zero_of_pull_eq_zero (Submodule.sub_mem _ hv hw) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

theorem le_of_map_le {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) (h : A.map (pull ν) ≤ B.map (pull ν)) :
    A ≤ B := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h ⟨a, ha, rfl⟩
  rw [← pull_injOn (hB hb) (hA ha) hab]
  exact hb

theorem eq_of_map_eq {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) (h : A.map (pull ν) = B.map (pull ν)) :
    A = B :=
  le_antisymm (le_of_map_le hA hB h.le) (le_of_map_le hB hA h.ge)

theorem map_le_iff {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) :
    A.map (pull ν) ≤ B.map (pull ν) ↔ A ≤ B :=
  ⟨le_of_map_le hA hB, fun h => Submodule.map_mono h⟩

theorem map_eq_iff {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) :
    A.map (pull ν) = B.map (pull ν) ↔ A = B :=
  ⟨eq_of_map_eq hA hB, fun h => h ▸ rfl⟩

theorem map_inf_eq {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) :
    (A ⊓ B).map (pull ν) = A.map (pull ν) ⊓ B.map (pull ν) := by
  refine le_antisymm (Submodule.map_inf_le _) ?_
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
  have := pull_injOn (hB hb) (hA ha) hab
  subst this
  exact ⟨b, ⟨ha, hb⟩, rfl⟩

theorem inf_eq_bot_iff_map {N : ℕ} {ν : Fin N → ι} {A B : Submodule F2 (ι → F2)}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) :
    A.map (pull ν) ⊓ B.map (pull ν) = ⊥ ↔ A ⊓ B = ⊥ := by
  rw [← map_inf_eq hA hB]
  constructor
  · intro h
    have hle : A ⊓ B ≤ suppSub ν := inf_le_left.trans hA
    refine eq_bot_iff.2 fun v hv => ?_
    have : pull ν v ∈ (A ⊓ B).map (pull ν) := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F2).2 (eq_zero_of_pull_eq_zero (hle hv) this)
  · intro h
    rw [h, Submodule.map_bot]

end EmbPull

/-! ## Label numbers as bit vectors -/

section Bits

/-- The coordinate vector of a label number: its binary digits. -/
def lv {e : ℕ} (n : Fin (2 ^ e)) : Fin e → F2 := finFunctionFinEquiv.symm n

/-- The label number of a coordinate vector. -/
def lvInv {e : ℕ} (v : Fin e → F2) : Fin (2 ^ e) := finFunctionFinEquiv v

@[simp] theorem lv_lvInv {e : ℕ} (v : Fin e → F2) : lv (lvInv v) = v :=
  finFunctionFinEquiv.symm_apply_apply v

@[simp] theorem lvInv_lv {e : ℕ} (n : Fin (2 ^ e)) : lvInv (lv n) = n :=
  finFunctionFinEquiv.apply_symm_apply n

theorem lv_val {e : ℕ} (n : Fin (2 ^ e)) (i : Fin e) :
    (show Fin 2 from lv n i).val = (n : ℕ) / 2 ^ (i : ℕ) % 2 :=
  finFunctionFinEquiv_symm_apply_val n i

theorem lv_eq_testBit {e : ℕ} (n : Fin (2 ^ e)) (i : Fin e) :
    lv n i = if (n : ℕ).testBit i then 1 else 0 := by
  have h := lv_val n i
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((n : ℕ) / 2 ^ (i : ℕ)) with h2 | h2
  · rw [h2] at h
    simp only [h2, decide_eq_true_eq, zero_ne_one, if_false]
    exact Fin.ext h
  · rw [h2] at h
    simp only [h2, decide_true, if_true]
    exact Fin.ext h

theorem xor_lt_two_pow {e a b : ℕ} (ha : a < 2 ^ e) (hb : b < 2 ^ e) : a ^^^ b < 2 ^ e :=
  Nat.xor_lt_two_pow ha hb

/-- **`xor` of label numbers is addition of coordinate vectors.** -/
theorem lv_xor {e : ℕ} (a b : Fin (2 ^ e)) :
    lv (⟨(a : ℕ) ^^^ (b : ℕ), xor_lt_two_pow a.2 b.2⟩ : Fin (2 ^ e)) = lv a + lv b := by
  funext i
  rw [Pi.add_apply, lv_eq_testBit, lv_eq_testBit, lv_eq_testBit]
  simp only [Nat.testBit_xor]
  cases (a : ℕ).testBit i <;> cases (b : ℕ).testBit i <;> decide

/-- A one-dimensional subspace of `F₂^e` has exactly one nonzero vector. -/
theorem exists_unique_nonzero_of_finrank_one {e : ℕ} {K : Submodule F2 (Fin e → F2)}
    (hK : Module.finrank F2 K = 1) :
    ∃ κ : Fin e → F2, κ ≠ 0 ∧ ∀ v, v ∈ K ↔ v = 0 ∨ v = κ := by
  obtain ⟨w, hw0, hspan⟩ := finrank_eq_one_iff'.1 hK
  refine ⟨(w : Fin e → F2), fun h => hw0 (Subtype.ext h), fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := hspan ⟨v, hv⟩
    have hc' : c • (w : Fin e → F2) = v := congrArg Subtype.val hc
    rcases (by decide : ∀ x : F2, x = 0 ∨ x = 1) c with rfl | rfl
    · left; rw [← hc', zero_smul]
    · right; rw [← hc', one_smul]
  · rintro (rfl | rfl)
    · exact K.zero_mem
    · exact w.2

/-- **Affine maps with a one-dimensional kernel have xor-coset fibres.**  For a surjective linear
`M : F₂^{e'+1} → F₂^{e'}` and a constant `ρ`, the map `σ ↦ M σ + ρ` on label numbers identifies
exactly the pairs `{σ, σ ⊕ τ}` for one nonzero `τ`. -/
theorem affine_fibre {e' : ℕ} (M : (Fin (e' + 1) → F2) →ₗ[F2] (Fin e' → F2))
    (hM : Function.Surjective M) (ρ : Fin e' → F2) :
    ∃ τ : ℕ, τ ≠ 0 ∧ τ < 2 ^ (e' + 1) ∧
      ∀ σ σ' : Fin (2 ^ (e' + 1)),
        (M (lv σ) + ρ = M (lv σ') + ρ ↔ ((σ' : ℕ) = σ ∨ (σ' : ℕ) = (σ : ℕ) ^^^ τ)) := by
  classical
  have hrank : Module.finrank F2 (LinearMap.ker M) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker M
    rw [LinearMap.range_eq_top.2 hM, finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    omega
  obtain ⟨κ, hκ0, hκ⟩ := exists_unique_nonzero_of_finrank_one hrank
  set τ : Fin (2 ^ (e' + 1)) := lvInv κ with hτ
  have hτ0 : (τ : ℕ) ≠ 0 := by
    intro h
    apply hκ0
    have : τ = ⟨0, by positivity⟩ := Fin.ext h
    rw [← lv_lvInv κ, ← hτ, this]
    funext i
    rw [lv_eq_testBit]
    simp
  refine ⟨τ, hτ0, τ.2, fun σ σ' => ?_⟩
  rw [add_left_inj]
  constructor
  · intro h
    have hker : lv σ' - lv σ ∈ LinearMap.ker M := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    rcases (hκ _).1 hker with h0 | h1
    · left
      have : lv σ' = lv σ := sub_eq_zero.1 h0
      have := congrArg lvInv this
      rw [lvInv_lv, lvInv_lv] at this
      rw [this]
    · right
      have hv : lv σ' = lv (⟨(σ : ℕ) ^^^ (τ : ℕ), xor_lt_two_pow σ.2 τ.2⟩ : Fin _) := by
        rw [lv_xor, hτ, lv_lvInv, ← h1]
        abel
      have := congrArg lvInv hv
      rw [lvInv_lv, lvInv_lv] at this
      rw [this]
  · rintro (h | h)
    · rw [show σ' = σ from Fin.ext h]
    · have hσ' : σ' = ⟨(σ : ℕ) ^^^ (τ : ℕ), xor_lt_two_pow σ.2 τ.2⟩ := Fin.ext h
      have hk : M κ = 0 := LinearMap.mem_ker.1 ((hκ κ).2 (Or.inr rfl))
      rw [hσ', lv_xor, hτ, lv_lvInv, map_add, hk, add_zero]

end Bits

end Hardness.BhangaleKhot.Poly.FE
