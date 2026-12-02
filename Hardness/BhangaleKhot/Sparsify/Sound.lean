import Hardness.BhangaleKhot.Sparsify.Correct

/-!
# Soundness of the post-processing

`sparsify_no`: under `FracNo Γ ε κ` with `Γ x ≥ c₀ x² - x₀` on `[0, 1]` and explicit numerical
conditions on `(β, R, dRate, Dmax)`, with probability `≥ 2/3` every independent set of the output
graph has density `≤ 3β`.

Here `G₂` (`edges2`) is the graph of proper samples (samples whose two copies differ), a copy is
bad (`Bad`) when more than `Dmax` proper samples touch it, and `G₃` (`edges3`) keeps the proper
samples avoiding bad copies.  Deterministic part (`gapISNo_of_good`): if no `⌈βN⌉`-set of copies
is independent in `G₂` and at most `βN` copies are bad, then every independent set of `G₃` (plus
the two-vertex gadget) has size `≤ (⌈βN⌉ - 1) + βN + 2 ≤ 3β (N + 2)`.  The probabilistic part
bounds the two failure events: some `⌈βN⌉`-set is independent in `G₂` (Step 2, union bound over
sets), and more than `βN` copies are bad (Step 3, binomial tail and Markov's inequality).
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open Finset UniqueGames.DKKMS BhangaleKhot.Poly.Apps

variable (P : Params) {T : WeightedTupleInstance}

/-! ## Sizes -/

/-- `V = Σ vmult`. -/
abbrev vtot (T : WeightedTupleInstance) : ℕ := ∑ v, T.vmult v

theorem nCopies_eq_real : (nCopies P T : ℝ) = P.R * T.nV * vtot T + T.nV := by
  unfold nCopies copies blowK
  push_cast
  rw [sum_add_distrib, ← mul_sum]
  simp

theorem vtot_ge_one : (1 : ℝ) ≤ vtot T := by exact_mod_cast T.vtotal_pos

theorem nV_ge_one : (1 : ℝ) ≤ T.nV := by exact_mod_cast T.nV_pos

/-- `K V ≤ N`. -/
theorem KV_le_N : (P.R * T.nV * vtot T : ℝ) ≤ nCopies P T := by
  rw [nCopies_eq_real]; linarith [nV_ge_one (T := T)]

/-- `nV ≤ N / R`, i.e. `R nV ≤ N`. -/
theorem R_nV_le_N : (P.R * T.nV : ℝ) ≤ nCopies P T := by
  have := KV_le_N P (T := T)
  have h1 : (P.R * T.nV : ℝ) ≤ P.R * T.nV * vtot T :=
    le_mul_of_one_le_right (by positivity) (vtot_ge_one (T := T))
  linarith

theorem R_le_N : (P.R : ℝ) ≤ nCopies P T := by
  have := R_nV_le_N P (T := T)
  have : (P.R : ℝ) ≤ P.R * T.nV := le_mul_of_one_le_right (by positivity) (nV_ge_one (T := T))
  linarith

theorem vw_eq (v : Fin T.nV) : T.vw v = (T.vmult v : ℝ) / vtot T := by
  unfold WeightedTupleInstance.vw; push_cast; rfl

/-- `copies v = K V vw(v) + 1`. -/
theorem copies_eq (v : Fin T.nV) :
    (copies P T v : ℝ) = P.R * T.nV * vtot T * T.vw v + 1 := by
  rw [vw_eq]
  unfold copies blowK
  have : (vtot T : ℝ) ≠ 0 := by linarith [vtot_ge_one (T := T)]
  push_cast at this ⊢
  field_simp

/-! ## A set of copies as a fractional set -/

theorem card_aset (S' : Finset (Copy P T)) (v : Fin T.nV) :
    (aset P S' v).card = (S'.filter fun u => u.1 = v).card := by
  unfold aset
  rw [card_map]
  refine card_bij (fun i _ => (⟨v, i⟩ : Copy P T)) (fun i hi => ?_) (fun i _ j _ h => ?_)
    (fun u hu => ?_)
  · exact mem_filter.2 ⟨(mem_filter.1 hi).2, rfl⟩
  · exact eq_of_heq (Sigma.mk.inj h).2
  · rcases u with ⟨w, i⟩
    obtain ⟨hu', hv⟩ := mem_filter.1 hu
    subst hv
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hu'⟩, rfl⟩

theorem card_eq_sum_aset (S' : Finset (Copy P T)) :
    (S'.card : ℝ) = ∑ v, ((aset P S' v).card : ℝ) := by
  rw [card_eq_sum_card_fiberwise (f := fun u : Copy P T => u.1) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  rw [card_aset]

/-- **The vertex fractions of a set of copies have weight `≥ |S'|/N - 1/R`.** -/
theorem cFracWeight_frac_ge (hR : 1 ≤ P.R) (S' : Finset (Copy P T)) :
    (S'.card : ℝ) / nCopies P T - 1 / P.R ≤ cFracWeight T (frac P S') := by
  have hKV : (0 : ℝ) < P.R * T.nV * vtot T := by
    have : (1 : ℝ) ≤ P.R := by exact_mod_cast hR
    have := vtot_ge_one (T := T); have := nV_ge_one (T := T); positivity
  have hN := KV_le_N P (T := T)
  have hNpos : (0 : ℝ) < nCopies P T := by linarith
  -- each vertex loses at most `1/(KV)`
  have hv : ∀ v, ((aset P S' v).card : ℝ) / nCopies P T
      ≤ T.vw v * frac P S' v + 1 / (P.R * T.nV * vtot T) := by
    intro v
    have hf0 := frac_nonneg P S' v
    have hf1 := frac_le_one P S' v
    have hc : (0 : ℝ) < copies P T v := by exact_mod_cast copies_pos P T v
    have hA : ((aset P S' v).card : ℝ) = frac P S' v * copies P T v := by
      unfold frac; field_simp
    rw [hA, copies_eq]
    have hvw := T.vw_nonneg v
    -- `f (KV vw + 1) / N ≤ f (KV vw + 1)/(KV) = f vw + f/(KV)`
    calc frac P S' v * (P.R * T.nV * vtot T * T.vw v + 1) / nCopies P T
        ≤ frac P S' v * (P.R * T.nV * vtot T * T.vw v + 1) / (P.R * T.nV * vtot T) :=
          div_le_div_of_nonneg_left (by positivity) hKV hN
      _ = T.vw v * frac P S' v + frac P S' v / (P.R * T.nV * vtot T) := by
          have hKV0 := hKV.ne'
          have h2 : (T.nV : ℝ) ≠ 0 := by linarith [nV_ge_one (T := T)]
          have h3 : (vtot T : ℝ) ≠ 0 := by linarith [vtot_ge_one (T := T)]
          have h4 : (P.R : ℝ) ≠ 0 := by
            intro h; rw [h] at hKV; simp at hKV
          rw [mul_add, add_div, mul_one]
          congr 1
          field_simp
      _ ≤ T.vw v * frac P S' v + 1 / (P.R * T.nV * vtot T) := by
          gcongr
  have hsum : (S'.card : ℝ) / nCopies P T ≤ cFracWeight T (frac P S') + T.nV / (P.R * T.nV * vtot T) := by
    rw [card_eq_sum_aset, sum_div]
    calc _ ≤ ∑ v, (T.vw v * frac P S' v + 1 / (P.R * T.nV * vtot T)) := sum_le_sum fun v _ => hv v
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold cFracWeight; ring
  have hle : (T.nV : ℝ) / (P.R * T.nV * vtot T) ≤ 1 / P.R := by
    have := vtot_ge_one (T := T); have := nV_ge_one (T := T)
    have hRp : (0 : ℝ) < P.R := by exact_mod_cast hR
    rw [div_le_div_iff₀ hKV hRp]
    nlinarith
  linarith

/-! ## Same-copy mass and irregular vertices -/

/-- `Σ_c [a = b] cw / copies(a) ≤ 1/R + Σ_v |margL v - vw v|`. -/
theorem sum_same_le (hk : T.k = 2) (hR : 1 ≤ P.R) :
    (∑ c, if av hk c = bv hk c then T.cw c / copies P T (av hk c) else 0)
      ≤ 1 / P.R + ∑ v, |margL T hk v - T.vw v| := by
  have hRp : (0 : ℝ) < P.R := by exact_mod_cast hR
  -- split each term by whether `vmult (a c) = 0`
  have hterm : ∀ c, (if av hk c = bv hk c then T.cw c / copies P T (av hk c) else 0)
      ≤ T.cw c / P.R + (if T.vmult (av hk c) = 0 then T.cw c else 0) := by
    intro c
    have hcw := T.cw_nonneg c
    have hc1 : (1 : ℝ) ≤ copies P T (av hk c) := by exact_mod_cast copies_pos P T _
    have hdiv : T.cw c / copies P T (av hk c) ≤ T.cw c := div_le_self hcw hc1
    split_ifs with h1 h2
    · linarith [div_nonneg hcw hRp.le]
    · -- `vmult ≥ 1`, so `copies ≥ K ≥ R`
      have hm : (1 : ℝ) ≤ T.vmult (av hk c) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
      have hcop : (P.R : ℝ) ≤ copies P T (av hk c) := by
        unfold copies blowK; push_cast
        have h1 := nV_ge_one (T := T)
        have h2 : (1 : ℝ) ≤ T.nV * T.vmult (av hk c) := one_le_mul_of_one_le_of_one_le h1 hm
        have : (P.R : ℝ) * 1 ≤ P.R * (T.nV * T.vmult (av hk c)) :=
          mul_le_mul_of_nonneg_left h2 hRp.le
        nlinarith
      have : T.cw c / copies P T (av hk c) ≤ T.cw c / P.R := div_le_div_of_nonneg_left hcw hRp hcop
      linarith
    · linarith [div_nonneg hcw hRp.le]
    · linarith [div_nonneg hcw hRp.le]
  refine (sum_le_sum fun c _ => hterm c).trans ?_
  rw [sum_add_distrib, ← sum_div, T.sum_cw]
  gcongr
  -- the zero-weight part is bounded by the marginal deviation at zero-weight vertices
  calc (∑ c, if T.vmult (av hk c) = 0 then T.cw c else 0)
      = ∑ c, ∑ v, if av hk c = v then (if T.vmult v = 0 then T.cw c else 0) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_ite_eq]; simp
    _ = ∑ v, ∑ c, if av hk c = v then (if T.vmult v = 0 then T.cw c else 0) else 0 := sum_comm
    _ = ∑ v, if T.vmult v = 0 then margL T hk v else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold margL
        split_ifs with h
        · rfl
        · simp
    _ ≤ ∑ v, |margL T hk v - T.vw v| := by
        refine sum_le_sum fun v _ => ?_
        split_ifs with h
        · have : T.vw v = 0 := by rw [vw_eq, h]; simp
          rw [this, sub_zero]; exact le_abs_self _
        · exact abs_nonneg _

/-- `v` is irregular: its edge marginals exceed four times its weight. -/
def Irreg (hk : T.k = 2) (v : Fin T.nV) : Prop := 4 * T.vw v < margL T hk v + margR T hk v

/-- The `ℓ¹` marginal deviation. -/
def regDev (hk : T.k = 2) : ℝ := (∑ v, |margL T hk v - T.vw v|) + ∑ v, |margR T hk v - T.vw v|

open Classical in
/-- **Irregular vertices carry at most half the marginal deviation.** -/
theorem sum_irreg_vw (hk : T.k = 2) :
    (∑ v ∈ univ.filter (Irreg hk), T.vw v) ≤ regDev hk / 2 := by
  have h : ∀ v ∈ univ.filter (Irreg hk), T.vw v
      ≤ (|margL T hk v - T.vw v| + |margR T hk v - T.vw v|) / 2 := by
    intro v hv
    have hi := (mem_filter.1 hv).2
    unfold Irreg at hi
    have := le_abs_self (margL T hk v - T.vw v)
    have := le_abs_self (margR T hk v - T.vw v)
    linarith
  refine (sum_le_sum h).trans ?_
  rw [← sum_div, sum_add_distrib]
  unfold regDev
  have h1 : ∑ v ∈ univ.filter (Irreg hk), |margL T hk v - T.vw v| ≤ ∑ v, |margL T hk v - T.vw v| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have h2 : ∑ v ∈ univ.filter (Irreg hk), |margR T hk v - T.vw v| ≤ ∑ v, |margR T hk v - T.vw v| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  linarith

open Classical in
/-- **Few copies of irregular vertices:** `≤ N (regDev/2 + 1/R)`. -/
theorem card_irreg_copies (hk : T.k = 2) (hR : 1 ≤ P.R) :
    ((univ.filter fun u : Copy P T => Irreg hk u.1).card : ℝ)
      ≤ nCopies P T * (regDev hk / 2 + 1 / P.R) := by
  have hcard : ((univ.filter fun u : Copy P T => Irreg hk u.1).card : ℝ)
      = ∑ v ∈ univ.filter (Irreg hk), (copies P T v : ℝ) := by
    have : (univ.filter fun u : Copy P T => Irreg hk u.1)
        = (univ.filter (Irreg hk)).sigma fun v => (univ : Finset (Fin (copies P T v))) := by
      ext u; simp
    rw [this, card_sigma]
    push_cast
    simp
  rw [hcard]
  simp_rw [copies_eq]
  rw [sum_add_distrib, ← mul_sum, sum_const]
  have hirr := sum_irreg_vw hk
  have hKV := KV_le_N P (T := T)
  have hRn := R_nV_le_N P (T := T)
  have hRp : (0 : ℝ) < P.R := by exact_mod_cast hR
  have hcardle : ((univ.filter (Irreg (T := T) hk)).card : ℝ) ≤ T.nV := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hnV : (T.nV : ℝ) ≤ nCopies P T / P.R := by rw [le_div_iff₀ hRp]; linarith
  have hdev : 0 ≤ regDev hk := by
    unfold regDev
    exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hsum0 : 0 ≤ ∑ v ∈ univ.filter (Irreg hk), T.vw v := sum_nonneg fun v _ => T.vw_nonneg v
  have hKV0 : (0 : ℝ) ≤ P.R * T.nV * vtot T := by positivity
  rw [nsmul_eq_mul, mul_one]
  have e1 : (P.R * T.nV * vtot T : ℝ) * ∑ v ∈ univ.filter (Irreg hk), T.vw v
      ≤ nCopies P T * (regDev hk / 2) :=
    mul_le_mul hKV hirr hsum0 (by linarith)
  have e2 : nCopies P T * (regDev hk / 2 + 1 / P.R) = nCopies P T * (regDev hk / 2) +
      nCopies P T / P.R := by ring
  rw [e2]
  linarith

/-- **A copy of a regular vertex is hit by one sample with probability `≤ 5/N`.** -/
theorem prob_hit_regular (hk : T.k = 2) (hR : 8 ≤ P.R) (u : Copy P T) (hu : ¬ Irreg hk u.1) :
    probU (fun b : Block P T => (sample P hk b).1 = u ∨ (sample P hk b).2 = u)
      ≤ 5 / nCopies P T := by
  refine (prob_hit_le P hk u).trans ?_
  unfold Irreg at hu
  push_neg at hu
  have hRp : (8 : ℝ) ≤ P.R := by exact_mod_cast hR
  have hKVpos : (0 : ℝ) < P.R * T.nV * vtot T := by
    have := nV_ge_one (T := T); have := vtot_ge_one (T := T); positivity
  have hc : (0 : ℝ) < copies P T u.1 := by exact_mod_cast copies_pos P T _
  have hvw := T.vw_nonneg u.1
  -- `vw / copies ≤ 1/(KV)`
  have h1 : T.vw u.1 / copies P T u.1 ≤ 1 / (P.R * T.nV * vtot T) := by
    rw [div_le_div_iff₀ hc hKVpos, copies_eq]; nlinarith
  -- `1/(KV) ≤ (9/8)/N`
  have hN : (nCopies P T : ℝ) ≤ (P.R * T.nV * vtot T) * (9 / 8) := by
    rw [nCopies_eq_real]
    have hV := vtot_ge_one (T := T); have hn := nV_ge_one (T := T)
    have a1 : (P.R : ℝ) * T.nV * 1 ≤ P.R * T.nV * vtot T :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have a2 : (8 : ℝ) * T.nV ≤ P.R * T.nV := mul_le_mul_of_nonneg_right hRp (by positivity)
    nlinarith
  have hNpos : (0 : ℝ) < nCopies P T := by linarith [R_le_N P (T := T)]
  have h2 : (1 : ℝ) / (P.R * T.nV * vtot T) ≤ (9 / 8) / nCopies P T := by
    rw [div_le_div_iff₀ hKVpos hNpos]; linarith
  have hm : margL T hk u.1 + margR T hk u.1 ≤ 4 * T.vw u.1 := hu
  have he : (1 + eps0) ^ 2 ≤ 1.1 := by norm_num [eps0]
  have hmn : 0 ≤ margL T hk u.1 + margR T hk u.1 := by
    unfold margL margR
    exact add_nonneg (sum_nonneg fun c _ => by split_ifs <;> simp [T.cw_nonneg c])
      (sum_nonneg fun c _ => by split_ifs <;> simp [T.cw_nonneg c])
  calc (1 + eps0) ^ 2 * (margL T hk u.1 + margR T hk u.1) / copies P T u.1
      ≤ 1.1 * (4 * T.vw u.1) / copies P T u.1 := by
        apply div_le_div_of_nonneg_right _ hc.le
        exact mul_le_mul he hm hmn (by norm_num)
    _ = 4.4 * (T.vw u.1 / copies P T u.1) := by ring
    _ ≤ 4.4 * ((9 / 8) / nCopies P T) := by
        apply mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    _ ≤ 5 / nCopies P T := by
        rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hNpos.le; norm_num

/-! ## The deterministic NO structure -/

theorem indepIn_mono {E : Finset (Copy P T × Copy P T)} {S S' : Finset (Copy P T)} (h : S ⊆ S')
    (hS' : IndepIn P E S') : IndepIn P E S :=
  fun q hq hin => hS' q hq ⟨h hin.1, h hin.2⟩

open Classical in
/-- **Good coins give a NO graph.**  If no `s`-set of copies is independent in `G₂`
(`s ≤ βN + 1`) and at most `βN` copies are bad, every independent set of the output has size
`≤ 3β (N + 2)` (using `βN ≥ 2`). -/
theorem gapISNo_of_good (hk : T.k = 2) (ω : Coins P T) {β : ℝ} (s : ℕ)
    (hs : (s : ℝ) ≤ β * nCopies P T + 1) (hβN : 2 ≤ β * nCopies P T)
    (h1 : ∀ S' : Finset (Copy P T), S'.card = s → ¬ IndepIn P (edges2 P hk ω) S')
    (h2 : ((univ.filter (Bad P hk ω)).card : ℝ) ≤ β * nCopies P T) :
    Hardness.GapISNo (3 * β) (outGraph P hk ω) := by
  intro I hI
  have hI' : ∀ e ∈ outEdges P hk ω, ¬ (e.1 ∈ I ∧ e.2 ∈ I) := hI
  set J : Finset (Copy P T) := univ.filter fun u => vOf P u ∈ I ∧ ¬ Bad P hk ω u
  have hJ : IndepIn P (edges2 P hk ω) J := by
    intro q hq hin
    have hq1 := (mem_filter.1 hin.1).2
    have hq2 := (mem_filter.1 hin.2).2
    have hq3 : q ∈ edges3 P hk ω := mem_filter.2 ⟨hq, hq1.2, hq2.2⟩
    exact hI' _ ((mem_outEdges P).2 (Or.inr ⟨q, hq3, rfl⟩)) ⟨hq1.1, hq2.1⟩
  have hJs : J.card + 1 ≤ s := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨S', hS'J, hS'c⟩ := exists_subset_card_eq (show s ≤ J.card by omega)
    exact h1 S' hS'c (indepIn_mono P hS'J hJ)
  -- `I` is covered by the images of `J`, of the bad copies, and the two gadget vertices
  set A : Finset (Fin (nCopies P T + 2)) := (J ∪ univ.filter (Bad P hk ω)).image (vOf P)
  set G : Finset (Fin (nCopies P T + 2)) :=
    {Fin.natAdd (nCopies P T) 0, Fin.natAdd (nCopies P T) 1}
  have hcover : I ⊆ A ∪ G := by
    intro x hx
    by_cases hxv : x.val < nCopies P T
    · set u := (copyEquiv P).symm ⟨x.val, hxv⟩
      have hxu : x = vOf P u := by apply Fin.ext; simp [vOf, u]
      refine mem_union_left _ (mem_image.2 ⟨u, ?_, hxu.symm⟩)
      by_cases hb : Bad P hk ω u
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hb⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hxu ▸ hx, hb⟩)
    · refine mem_union_right _ ?_
      have hx2 : x.val < nCopies P T + 2 := x.2
      rcases (show x.val = nCopies P T ∨ x.val = nCopies P T + 1 by omega) with h | h
      · exact mem_insert.2 (Or.inl (Fin.ext (by simp [h])))
      · exact mem_insert.2 (Or.inr (mem_singleton.2 (Fin.ext (by simp [h]))))
  have hcard : (I.card : ℝ) ≤ J.card + (univ.filter (Bad P hk ω)).card + 2 := by
    have h3 : I.card ≤ A.card + G.card := (card_le_card hcover).trans (card_union_le _ _)
    have h4 : A.card ≤ J.card + (univ.filter (Bad P hk ω)).card :=
      card_image_le.trans (card_union_le _ _)
    have h5 : G.card ≤ 2 := card_le_two
    have : I.card ≤ J.card + (univ.filter (Bad P hk ω)).card + 2 := by omega
    exact_mod_cast this
  have hJR : (J.card : ℝ) + 1 ≤ s := by exact_mod_cast hJs
  change (I.card : ℝ) ≤ 3 * β * ((nCopies P T + 2 : ℕ) : ℝ)
  push_cast
  have hβ : 0 ≤ β := by
    by_contra h; push_neg at h
    have : β * nCopies P T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg _)
    linarith
  nlinarith

/-! ## Step 2: no large independent set in `G₂` -/

open Classical in
theorem indepIn_edges2_iff (hk : T.k = 2) (ω : Coins P T) (S' : Finset (Copy P T)) :
    IndepIn P (edges2 P hk ω) S' ↔
      ∀ t, ¬ ((sample P hk (ω t)).1 ≠ (sample P hk (ω t)).2 ∧
        ((sample P hk (ω t)).1 ∈ S' ∧ (sample P hk (ω t)).2 ∈ S')) := by
  constructor
  · intro h t ⟨hne, hin⟩
    exact h _ (mem_filter.2 ⟨mem_image.2 ⟨t, mem_univ _, rfl⟩, hne⟩) hin
  · intro h q hq hin
    obtain ⟨hqi, hne⟩ := mem_filter.1 hq
    obtain ⟨t, -, rfl⟩ := mem_image.1 hqi
    exact h t ⟨hne, hin⟩

/-- **One fixed set survives all samples with probability `≤ (1 - α)^m`.** -/
theorem prob_indep_le (hk : T.k = 2) (S' : Finset (Copy P T)) {α : ℝ}
    (hα : α ≤ probU (fun b : Block P T => (sample P hk b).1 ≠ (sample P hk b).2 ∧
      ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S'))) :
    probU (fun ω : Coins P T => IndepIn P (edges2 P hk ω) S') ≤ (1 - α) ^ nSamples P T := by
  rw [probU_congr (indepIn_edges2_iff P hk · S'),
    probU_forall (m := nSamples P T) (fun b : Block P T => ¬ ((sample P hk b).1 ≠ (sample P hk b).2 ∧
      ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S')))]
  have hsum := probU_add_not (fun b : Block P T => (sample P hk b).1 ≠ (sample P hk b).2 ∧
      ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S'))
  apply pow_le_pow_left₀ (probU_nonneg _)
  linarith

/-- Lower bound on the probability that one sample is a proper edge inside a set `S'` of copies:
`(1 - ε₀)³ · cFracEdge (frac S') - (1 + ε₀)³ · (same-copy mass)`. -/
theorem prob_proper_inside_ge (hk : T.k = 2) (S' : Finset (Copy P T)) :
    (1 - eps0) ^ 3 * cFracEdge T hk (frac P S')
        - (1 + eps0) ^ 3 * ∑ c, (if av hk c = bv hk c then T.cw c / copies P T (av hk c) else 0)
      ≤ probU (fun b : Block P T => (sample P hk b).1 ≠ (sample P hk b).2 ∧
          ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S')) := by
  have h1 := prob_inside_ge P hk S'
  have h2 := prob_same_le P hk
  have h3 : probU (fun b : Block P T => (sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S')
      ≤ probU (fun b : Block P T => (sample P hk b).1 ≠ (sample P hk b).2 ∧
          ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S')) +
        probU (fun b : Block P T => (sample P hk b).1 = (sample P hk b).2) := by
    refine (probU_mono fun b hb => ?_).trans (probU_or_le _ _)
    by_cases h : (sample P hk b).1 = (sample P hk b).2
    · exact Or.inr h
    · exact Or.inl ⟨h, hb⟩
  linarith

/-- `C(N, s) ≤ (e N / s)^s`. -/
theorem choose_le_exp (N s : ℕ) (hs : 0 < s) :
    (N.choose s : ℝ) ≤ (Real.exp 1 * N / s) ^ s := by
  have h1 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s N
  have h2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ (by positivity) s
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have h3 : (1 : ℝ) / s.factorial ≤ Real.exp s / (s : ℝ) ^ s := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (N.choose s : ℝ) ≤ (N : ℝ) ^ s * (1 / s.factorial) := by rw [mul_one_div]; exact h1
    _ ≤ (N : ℝ) ^ s * (Real.exp s / (s : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * N / s) ^ s := by
        rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
        field_simp

/-! ## Step 3: few bad copies -/

open Classical in
/-- **A regular copy is bad with probability `≤ e^{10 dRate} 2^{-(Dmax+1)}`** (binomial tail). -/
theorem prob_bad_regular (hk : T.k = 2) (hR : 8 ≤ P.R) (u : Copy P T) (hu : ¬ Irreg hk u.1) :
    probU (fun ω : Coins P T => Bad P hk ω u)
      ≤ Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) := by
  have hp : probU (fun b : Block P T => Hits P u (sample P hk b)) ≤ 5 / nCopies P T :=
    (probU_mono fun b hb => hb.2).trans (prob_hit_regular P hk hR u hu)
  have htail := probU_count_ge_le' (m := nSamples P T)
    (fun b : Block P T => Hits P u (sample P hk b)) (P.Dmax + 1)
  have hev : ∀ ω : Coins P T, Bad P hk ω u ↔
      P.Dmax + 1 ≤ (univ.filter fun t => Hits P u (sample P hk (ω t))).card := by
    intro ω; unfold Bad deg2; exact Iff.rfl
  rw [probU_congr hev]
  refine htail.trans ?_
  have hNpos : (0 : ℝ) < nCopies P T := by exact_mod_cast nCopies_pos P T
  have hmp : (nSamples P T : ℝ) * probU (fun b : Block P T => Hits P u (sample P hk b))
      ≤ 5 * P.dRate := by
    calc (nSamples P T : ℝ) * probU (fun b : Block P T => Hits P u (sample P hk b))
        ≤ (P.dRate * nCopies P T : ℕ) * (5 / nCopies P T) :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = 5 * P.dRate := by push_cast; field_simp
  have h0 : 0 ≤ (nSamples P T : ℝ) * probU (fun b : Block P T => Hits P u (sample P hk b)) :=
    mul_nonneg (Nat.cast_nonneg _) (probU_nonneg _)
  set n := P.Dmax + 1
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc ((nSamples P T : ℝ) * probU (fun b : Block P T => Hits P u (sample P hk b))) ^ n
        / n.factorial ≤ (5 * P.dRate : ℝ) ^ n / n.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hmp n) hfac.le
    _ = (1 / 2) ^ n * ((10 * P.dRate : ℝ) ^ n / n.factorial) := by
        rw [← mul_div_assoc, ← mul_pow]; ring_nf
    _ ≤ (1 / 2) ^ n * Real.exp (10 * P.dRate) :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
          (by positivity)
    _ = _ := by ring

open Classical in
/-- **At most `βN` bad copies, with probability `≥ 5/6`.** -/
theorem prob_many_bad_le (hk : T.k = 2) (hR : 8 ≤ P.R) {β κ : ℝ} (hβ : 0 < β)
    (hreg : regDev hk ≤ κ) (hκ : κ / 2 + 1 / P.R ≤ β / 2)
    (hdeg : Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12) :
    probU (fun ω : Coins P T => β * nCopies P T < ((univ.filter (Bad P hk ω)).card : ℝ))
      ≤ 1 / 6 := by
  have hNpos : (0 : ℝ) < nCopies P T := by exact_mod_cast nCopies_pos P T
  have hR1 : 1 ≤ P.R := by omega
  have hirr := card_irreg_copies P hk hR1
  set U := univ.filter fun u : Copy P T => ¬ Irreg hk u.1
  -- many bad copies force many bad regular copies
  have hstep : ∀ ω : Coins P T, β * nCopies P T < ((univ.filter (Bad P hk ω)).card : ℝ) →
      β * nCopies P T / 2 < ((U.filter fun u => Bad P hk ω u).card : ℝ) := by
    intro ω hω
    have hsplit : (univ.filter (Bad P hk ω)) ⊆ (U.filter fun u => Bad P hk ω u) ∪
        univ.filter fun u : Copy P T => Irreg hk u.1 := by
      intro u hu
      by_cases hi : Irreg hk u.1
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hi⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hi⟩, (mem_filter.1 hu).2⟩)
    have hc := (card_le_card hsplit).trans (card_union_le _ _)
    have hc' : ((univ.filter (Bad P hk ω)).card : ℝ) ≤ ((U.filter fun u => Bad P hk ω u).card : ℝ)
        + ((univ.filter fun u : Copy P T => Irreg hk u.1).card : ℝ) := by exact_mod_cast hc
    have : (nCopies P T : ℝ) * (regDev hk / 2 + 1 / P.R) ≤ β * nCopies P T / 2 := by
      have h1 : regDev hk / 2 + 1 / P.R ≤ β / 2 := by linarith
      nlinarith
    linarith
  have hβN : 0 < β * nCopies P T / 2 := by positivity
  refine (probU_mono (Q := fun ω : Coins P T =>
    β * nCopies P T / 2 < ((U.filter fun u => Bad P hk ω u).card : ℝ)) hstep).trans ?_
  refine (probU_lt_count_le U (fun u ω => Bad P hk ω u) hβN).trans ?_
  have hsum : ∑ u ∈ U, probU (fun ω : Coins P T => Bad P hk ω u) ≤ nCopies P T * (β / 12) := by
    calc ∑ u ∈ U, probU (fun ω : Coins P T => Bad P hk ω u)
        ≤ ∑ _u ∈ U, β / 12 := sum_le_sum fun u hu =>
          (prob_bad_regular P hk hR u (mem_filter.1 hu).2).trans hdeg
      _ = U.card * (β / 12) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ nCopies P T * (β / 12) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : U.card ≤ nCopies P T := (card_filter_le _ _).trans (by rw [card_univ, card_copy])
          exact_mod_cast this
  rw [div_le_iff₀ hβN]
  nlinarith

/-! ## Assembly -/

/-- The per-sample density threshold. -/
def alphaS (P : Params) (c₀ x₀ ε κ β : ℝ) : ℝ :=
  (1 - eps0) ^ 3 * (c₀ * (β - 1 / P.R) ^ 2 - x₀ - ε) - (1 + eps0) ^ 3 * (1 / P.R + κ)

theorem exp_neg_two_le : Real.exp (-2) ≤ 1 / 6 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- **Soundness of the post-processing** (Steps 2–3 of the post-processing theorem of [AKS11]):
if the binary instance `T` is fractionally `(Γ, ε)`-dense with `Γ x ≥ c₀ x² - x₀` on `[0, 1]`,
its marginal deviation is at most `κ`, and the numerical conditions on `β`, `R`, `dRate`,
`Dmax` hold, then with probability at least `2/3` over the coins every independent set of
`outGraph P hk ω` has density at most `3β`. -/
theorem sparsify_no (hk : T.k = 2) {Γ : ℝ → ℝ} {ε κ β c₀ x₀ : ℝ}
    (hden : ∀ f : Fin T.nV → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      Γ (cFracWeight T f) - ε ≤ cFracEdge T hk f)
    (hreg : regDev hk ≤ κ)
    (hΓ : ∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ Γ x) (hc₀ : 0 ≤ c₀)
    (hR : 8 ≤ P.R) (hβ1 : β ≤ 1) (hβR : 3 ≤ β * P.R)
    (hα : 2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ ε κ β)
    (hdeg : Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12)
    (hκ : κ / 2 + 1 / P.R ≤ β / 2) :
    2 / 3 ≤ probU (fun ω : Coins P T => Hardness.GapISNo (3 * β) (outGraph P hk ω)) := by
  classical
  have hRp : (0 : ℝ) < P.R := by
    have : (8 : ℝ) ≤ P.R := by exact_mod_cast hR
    linarith
  have hβ : 0 < β := by
    by_contra h; push_neg at h
    have : β * P.R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hRp.le
    linarith
  have hN := R_le_N P (T := T)
  have hNpos : (0 : ℝ) < nCopies P T := by linarith
  have hβN : 3 ≤ β * nCopies P T := le_trans hβR (mul_le_mul_of_nonneg_left hN hβ.le)
  set s := ⌈β * nCopies P T⌉₊ with hs_def
  have hs1 : β * nCopies P T ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < β * nCopies P T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hspos : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  -- the two failure events
  set E1 := fun ω : Coins P T =>
    ∃ S' ∈ (univ : Finset (Copy P T)).powersetCard s, IndepIn P (edges2 P hk ω) S'
  set E2 := fun ω : Coins P T => β * nCopies P T < ((univ.filter (Bad P hk ω)).card : ℝ)
  have hgood : ∀ ω, ¬ (E1 ω ∨ E2 ω) → Hardness.GapISNo (3 * β) (outGraph P hk ω) := by
    intro ω hω
    push_neg at hω
    refine gapISNo_of_good P hk ω s hs2.le (by linarith) (fun S' hS' hind => ?_) (not_lt.1 hω.2)
    exact hω.1 ⟨S', mem_powersetCard.2 ⟨subset_univ _, hS'⟩, hind⟩
  -- Step 2
  have hE1 : probU E1 ≤ 1 / 6 := by
    have hαS : ∀ S' ∈ (univ : Finset (Copy P T)).powersetCard s,
        alphaS P c₀ x₀ ε κ β ≤ probU (fun b : Block P T => (sample P hk b).1 ≠ (sample P hk b).2 ∧
          ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S')) := by
      intro S' hS'
      have hcard : S'.card = s := (mem_powersetCard.1 hS').2
      refine le_trans ?_ (prob_proper_inside_ge P hk S')
      have hfw := cFracWeight_frac_ge P (by omega) S'
      rw [hcard] at hfw
      have hfw' : β - 1 / P.R ≤ cFracWeight T (frac P S') := by
        have : β ≤ (s : ℝ) / nCopies P T := by rw [le_div_iff₀ hNpos]; linarith
        linarith
      have hfw0 : 0 ≤ β - 1 / P.R := by
        rw [sub_nonneg, div_le_iff₀ hRp]; linarith
      have hfr : ∀ v, 0 ≤ frac P S' v ∧ frac P S' v ≤ 1 :=
        fun v => ⟨frac_nonneg P S' v, frac_le_one P S' v⟩
      have hfw1 : cFracWeight T (frac P S') ≤ 1 := by
        unfold cFracWeight
        calc ∑ v, T.vw v * frac P S' v ≤ ∑ v, T.vw v * 1 :=
              sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hfr v).2 (T.vw_nonneg v)
          _ = 1 := by simp [T.sum_vw]
      have hd := hden _ hfr
      have hg := hΓ _ (le_trans hfw0 hfw') hfw1
      have hsq : c₀ * (β - 1 / P.R) ^ 2 ≤ c₀ * cFracWeight T (frac P S') ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfw0 hfw' 2) hc₀
      have hce : c₀ * (β - 1 / P.R) ^ 2 - x₀ - ε ≤ cFracEdge T hk (frac P S') := by linarith
      have hsame := sum_same_le P hk (by omega)
      have hdev : ∑ v, |margL T hk v - T.vw v| ≤ κ := by
        refine le_trans ?_ hreg
        unfold regDev
        have : 0 ≤ ∑ v, |margR T hk v - T.vw v| := sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have e1 : (0 : ℝ) ≤ (1 - eps0) ^ 3 := by norm_num [eps0]
      have e2 : (0 : ℝ) ≤ (1 + eps0) ^ 3 := by norm_num [eps0]
      unfold alphaS
      have := mul_le_mul_of_nonneg_left hce e1
      have := mul_le_mul_of_nonneg_left (hsame.trans (by linarith : 1 / (P.R : ℝ) +
        ∑ v, |margL T hk v - T.vw v| ≤ 1 / P.R + κ)) e2
      linarith
    have hα0 : 0 ≤ alphaS P c₀ x₀ ε κ β := by
      have hL : 1 ≤ Real.log (Real.exp 1 / β) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hβ.ne', Real.log_exp]
        have : Real.log β ≤ 0 := Real.log_nonpos hβ.le hβ1
        linarith
      by_contra h
      push_neg at h
      have : (P.dRate : ℝ) * alphaS P c₀ x₀ ε κ β ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      nlinarith
    calc probU E1 ≤ ∑ S' ∈ (univ : Finset (Copy P T)).powersetCard s,
          probU (fun ω : Coins P T => IndepIn P (edges2 P hk ω) S') := probU_union_le _ _
      _ ≤ ∑ S' ∈ (univ : Finset (Copy P T)).powersetCard s,
          (1 - alphaS P c₀ x₀ ε κ β) ^ nSamples P T :=
          sum_le_sum fun S' hS' => prob_indep_le P hk S' (hαS S' hS')
      _ = ((nCopies P T).choose s : ℝ) * (1 - alphaS P c₀ x₀ ε κ β) ^ nSamples P T := by
          rw [sum_const, card_powersetCard, card_univ, card_copy, nsmul_eq_mul]
      _ ≤ 1 / 6 := by
          have hL : 1 ≤ Real.log (Real.exp 1 / β) := by
            rw [Real.log_div (Real.exp_pos 1).ne' hβ.ne', Real.log_exp]
            have : Real.log β ≤ 0 := Real.log_nonpos hβ.le hβ1
            linarith
          set α := alphaS P c₀ x₀ ε κ β
          set L := Real.log (Real.exp 1 / β)
          -- `α ≤ 1`, witnessed by any `s`-set
          have hsN : s ≤ nCopies P T := by
            have : (s : ℝ) ≤ nCopies P T := by
              have h' : β * (nCopies P T : ℝ) ≤ nCopies P T := by nlinarith
              have := Nat.ceil_le.2 h'
              exact_mod_cast this
            exact_mod_cast this
          obtain ⟨S₀, hS₀⟩ : ((univ : Finset (Copy P T)).powersetCard s).Nonempty :=
            powersetCard_nonempty.2 (by rw [card_univ, card_copy]; exact hsN)
          have hα1 : α ≤ 1 := (hαS S₀ hS₀).trans (probU_le_one _)
          have hch := choose_le_exp (nCopies P T) s hspos
          have hratio : Real.exp 1 * nCopies P T / s ≤ Real.exp 1 / β := by
            rw [div_le_div_iff₀ (by exact_mod_cast hspos) hβ]
            have := Real.exp_pos 1
            nlinarith
          have hch' : ((nCopies P T).choose s : ℝ) ≤ Real.exp (s * L) := by
            refine hch.trans ?_
            rw [mul_comm (s : ℝ) L]
            calc (Real.exp 1 * nCopies P T / s) ^ s ≤ (Real.exp 1 / β) ^ s :=
                  pow_le_pow_left₀ (by positivity) hratio s
              _ = Real.exp (L * s) := by
                  rw [mul_comm L, Real.exp_nat_mul, Real.exp_log (by positivity)]
          have hpow : (1 - α) ^ nSamples P T ≤ Real.exp (-(α * nSamples P T)) := by
            calc (1 - α) ^ nSamples P T ≤ Real.exp (-α) ^ nSamples P T := by
                  apply pow_le_pow_left₀ (by linarith)
                  have := Real.add_one_le_exp (-α); linarith
              _ = Real.exp (-(α * nSamples P T)) := by
                  rw [← Real.exp_nat_mul]; ring_nf
          have hm : (nSamples P T : ℝ) = P.dRate * nCopies P T := by
            unfold nSamples; push_cast; ring
          have hexp : s * L - α * nSamples P T ≤ -2 := by
            rw [hm]
            have h1 : 2 * β * L * nCopies P T ≤ P.dRate * α * nCopies P T :=
              mul_le_mul_of_nonneg_right hα hNpos.le
            have h2 : (s : ℝ) * L ≤ (β * nCopies P T + 1) * L :=
              mul_le_mul_of_nonneg_right hs2.le (by linarith)
            nlinarith
          calc ((nCopies P T).choose s : ℝ) * (1 - α) ^ nSamples P T
              ≤ Real.exp (s * L) * Real.exp (-(α * nSamples P T)) :=
                mul_le_mul hch' hpow (pow_nonneg (by linarith) _) (Real.exp_pos _).le
            _ = Real.exp (s * L - α * nSamples P T) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-2) := Real.exp_le_exp.2 hexp
            _ ≤ 1 / 6 := exp_neg_two_le
  have hE2 : probU E2 ≤ 1 / 6 := prob_many_bad_le P hk hR hβ hreg hκ hdeg
  have hor := probU_or_le E1 E2
  have hnot := probU_add_not (fun ω => E1 ω ∨ E2 ω)
  have hmono := probU_mono (Q := fun ω : Coins P T => Hardness.GapISNo (3 * β) (outGraph P hk ω))
    (P := fun ω => ¬ (E1 ω ∨ E2 ω)) hgood
  linarith

end Hardness.BhangaleKhot.Sparsify
