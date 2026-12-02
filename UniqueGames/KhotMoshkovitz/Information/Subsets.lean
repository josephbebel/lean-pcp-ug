import UniqueGames.KhotMoshkovitz.Information.Increment
import Mathlib.Data.Finset.Powerset
import UniqueGames.KhotMoshkovitz.Information.Pinsker

/-!
# Lemma 8.5 of Khot–Moshkovitz: conditioning independent bits on an event

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Lemma 8.5.

For independent bits `x ∼ ∏ κ i` and an event `E` of probability at least `2^(-d)`, the average
over `k`-subsets `S` of the `L¹` distance between the laws of `x_S` given `E` and unconditioned
is at most `√(2 ln 2 · d k / n)` (`lemma_8_5`). The paper's proof partitions the coordinates into
blocks of size `k`, which requires `k ∣ n`. Here the bound comes from a recurrence over all
`k`-subsets (`subsetRelEnt_sum_succ`), which gives
`∑_{|S| = k} D(ν_S ‖ μ_S) ≤ choose (n - 1) (k - 1) · D(ν ‖ μ)` for every `1 ≤ k ≤ n`
(`subsetRelEnt_sum_le`), followed by Pinsker's inequality (`lemma_8_4`).
-/

open Probability

namespace UniqueGames.KhotMoshkovitz

/-- The restriction of `x` to the coordinates in `S`, padded with `false` outside `S`. -/
def subsetWord {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then x i else false

/-- The relative entropy `D(ν_S ‖ μ_S)` between the laws of the coordinates in `S` under `ν` and
under the product law `μ = ∏ κ i`, computed through `subsetWord S`. -/
noncomputable def subsetRelEnt {n : ℕ} (κ : Fin n → FDist Bool)
    (ν : FDist (Fin n → Bool)) (S : Finset (Fin n)) : ℝ :=
  FDist.relEnt (ν.map (subsetWord S)) ((FDist.pi κ).map (subsetWord S))

/-- A map with a left inverse preserves relative entropy. -/
theorem relEnt_map_leftInverse {A B : Type*} [Fintype A] [Fintype B]
    (ν μ : FDist A) (f : A → B) (g : B → A) (h : Function.LeftInverse g f)
    (hac : ∀ a, ν.p a ≠ 0 → μ.p a ≠ 0) :
    FDist.relEnt (ν.map f) (μ.map f) = FDist.relEnt ν μ := by
  have hback (ρ : FDist A) : (ρ.map f).map g = ρ := by
    rw [FDist.map_map, show (fun x => g (f x)) = id from funext h, FDist.map_id]
  apply le_antisymm (FDist.relEnt_map_le ν μ hac f)
  have hb := FDist.relEnt_map_le (ν.map f) (μ.map f) (FDist.map_ac ν μ hac f) g
  rw [hback, hback] at hb
  exact hb

/-- The one-coordinate step of the subset recurrence, for `S ⊆ Fin n` viewed inside `Fin (n + 1)`:
the subset relative entropy of `S` equals that of the first `n` coordinates' marginal, and adding
the last coordinate to `S` costs at most the increment `D(ν ‖ μ) - D(ν_{<n} ‖ μ_{<n})`. -/
theorem subsetRelEnt_succ {n : ℕ}
    (κ : Fin (n + 1) → FDist Bool) (ν : FDist (Fin (n + 1) → Bool))
    (hac : ∀ x, ν.p x ≠ 0 → (FDist.pi κ).p x ≠ 0) (S : Finset (Fin n)) :
    subsetRelEnt κ ν (S.map Fin.castSuccEmb) =
        subsetRelEnt (fun i : Fin n => κ i.castSucc) (ν.map (fun x (i : Fin n) => x i.castSucc)) S ∧
    subsetRelEnt κ ν (insert (Fin.last n) (S.map Fin.castSuccEmb)) ≤
      subsetRelEnt (fun i : Fin n => κ i.castSucc) (ν.map (fun x (i : Fin n) => x i.castSucc)) S +
        FDist.relEnt ν (FDist.pi κ) -
        FDist.relEnt (ν.map (fun x (i : Fin n) => x i.castSucc))
          (FDist.pi (fun i : Fin n => κ i.castSucc)) := by
  classical
  let init : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x (i : Fin n) => x i.castSucc
  let split : (Fin (n + 1) → Bool) → (Fin n → Bool) × Bool :=
    fun x => (init x, x (Fin.last n))
  let join : (Fin n → Bool) × Bool → (Fin (n + 1) → Bool) :=
    fun z => FDist.finSnoc z.1 z.2
  let obs : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x => subsetWord S (init x)
  let pairObs : (Fin (n + 1) → Bool) → (Fin n → Bool) × Bool :=
    fun x => (obs x, x (Fin.last n))
  have hsplitjoin : Function.LeftInverse split join := by
    intro z
    apply Prod.ext
    · funext i
      simp [split, join, init]
    · simp [split, join, FDist.finSnoc]
  have hinitempty : Function.LeftInverse init (fun x => FDist.finSnoc x false) := by
    intro x
    funext i
    simp [init]
  have hbase : (FDist.pi κ).map split =
      (FDist.pi (fun i : Fin n => κ i.castSucc)).prod (κ (Fin.last n)) :=
    FDist.piFin_succ_map_init_last κ
  have hprefix : (FDist.pi κ).map init = FDist.pi (fun i : Fin n => κ i.castSucc) := by
    have h := congrArg (fun ρ => ρ.map Prod.fst) hbase
    rw [FDist.map_map, FDist.prod_map_fst] at h
    exact h
  have hnone (x : Fin (n + 1) → Bool) :
      subsetWord (S.map Fin.castSuccEmb) x = FDist.finSnoc (obs x) false := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [subsetWord, FDist.finSnoc]
    · simp [subsetWord, obs, init]
  have hsome (x : Fin (n + 1) → Bool) :
      subsetWord (insert (Fin.last n) (S.map Fin.castSuccEmb)) x = join (pairObs x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [subsetWord, join, pairObs, FDist.finSnoc]
    · simp [subsetWord, join, pairObs, obs, init]
  have hmarg : (FDist.pi κ).map obs =
      (FDist.pi (fun i : Fin n => κ i.castSucc)).map (subsetWord S) := by
    rw [← hprefix, FDist.map_map]
  have hpair : (FDist.pi κ).map pairObs =
      ((FDist.pi (fun i : Fin n => κ i.castSucc)).map (subsetWord S)).prod
        (κ (Fin.last n)) := by
    have h := congrArg (fun ρ => ρ.map (fun z => (subsetWord S z.1, z.2))) hbase
    rw [FDist.map_map] at h
    have hp := FDist.prod_map_pair (FDist.pi (fun i : Fin n => κ i.castSucc))
      (κ (Fin.last n)) (subsetWord S) id
    simp only [FDist.map_id, id_eq] at hp
    rw [hp] at h
    exact h
  have hexclude : subsetRelEnt κ ν (S.map Fin.castSuccEmb) =
      subsetRelEnt (fun i : Fin n => κ i.castSucc) (ν.map init) S := by
    have h := relEnt_map_leftInverse (ν.map obs) ((FDist.pi κ).map obs)
      (fun x => FDist.finSnoc x false) init hinitempty (FDist.map_ac ν _ hac obs)
    rw [FDist.map_map, FDist.map_map] at h
    rw [show (fun x => FDist.finSnoc (obs x) false) =
      subsetWord (S.map Fin.castSuccEmb) from funext (fun x => (hnone x).symm)] at h
    rw [hmarg] at h
    unfold subsetRelEnt
    rw [FDist.map_map]
    exact h
  have hinclude : subsetRelEnt κ ν (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      FDist.relEnt (ν.map pairObs)
        (((FDist.pi (fun i : Fin n => κ i.castSucc)).map (subsetWord S)).prod
          (κ (Fin.last n))) := by
    have h := relEnt_map_leftInverse (ν.map pairObs) ((FDist.pi κ).map pairObs)
      join split hsplitjoin (FDist.map_ac ν _ hac pairObs)
    rw [FDist.map_map, FDist.map_map] at h
    rw [show (fun x => join (pairObs x)) =
      subsetWord (insert (Fin.last n) (S.map Fin.castSuccEmb)) from
        funext (fun x => (hsome x).symm)] at h
    rw [hpair] at h
    exact h
  refine ⟨hexclude, ?_⟩
  rw [hinclude]
  have hstep := relEnt_last_increment_le κ ν (subsetWord S) hac
  unfold subsetRelEnt
  rw [FDist.map_map]
  dsimp [pairObs, obs, init] at *
  linarith only [hstep]

/-- A sum over the `(k + 1)`-subsets of `Fin (n + 1)` splits into the subsets not containing the
last coordinate (images of `(k + 1)`-subsets of `Fin n`) and those containing it (images of
`k`-subsets of `Fin n` with the last coordinate inserted). -/
theorem sum_powersetCard_fin_succ {n : ℕ} (k : ℕ)
    (F : Finset (Fin (n + 1)) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1), F S) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        F (S.map Fin.castSuccEmb)) +
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        F (insert (Fin.last n) (S.map Fin.castSuccEmb)) := by
  classical
  let U : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
  have hlast : Fin.last n ∉ U := by simp [U]
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) U := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [U]
  have hdisjoint : Disjoint (U.powersetCard (k + 1))
      ((U.powersetCard k).image (insert (Fin.last n))) := by
    rw [Finset.disjoint_left]
    intro S hS hin
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hin
    exact hlast ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert (Fin.last n)) (↑(U.powersetCard k) : Set (Finset (Fin (n + 1)))) := by
    intro S hS T hT heq
    have hs : Fin.last n ∉ S := fun h => hlast ((Finset.mem_powersetCard.mp hS).1 h)
    have ht : Fin.last n ∉ T := fun h => hlast ((Finset.mem_powersetCard.mp hT).1 h)
    have he := congrArg (fun s => s.erase (Fin.last n)) heq
    simp [hs, ht] at he
    exact he
  rw [huniv, Finset.powersetCard_succ_insert hlast k, Finset.sum_union hdisjoint,
    Finset.sum_image hinj]
  dsimp [U]
  rw [Finset.powersetCard_map, Finset.sum_map, Finset.powersetCard_map, Finset.sum_map]
  rfl

/-- The subset recurrence: the sum of subset relative entropies over `(k + 1)`-subsets of
`Fin (n + 1)` is at most the corresponding sums over `(k + 1)`- and `k`-subsets of `Fin n` plus
`choose n k` times the increment from revealing the last coordinate. -/
theorem subsetRelEnt_sum_succ {n : ℕ} (k : ℕ)
    (κ : Fin (n + 1) → FDist Bool) (ν : FDist (Fin (n + 1) → Bool))
    (hac : ∀ x, ν.p x ≠ 0 → (FDist.pi κ).p x ≠ 0) :
    (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1), subsetRelEnt κ ν S) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        subsetRelEnt (fun i => κ i.castSucc) (ν.map (fun x i => x i.castSucc)) S) +
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        subsetRelEnt (fun i => κ i.castSucc) (ν.map (fun x i => x i.castSucc)) S) +
      (Nat.choose n k : ℝ) * (FDist.relEnt ν (FDist.pi κ) -
        FDist.relEnt (ν.map (fun x (i : Fin n) => x i.castSucc))
          (FDist.pi (fun i : Fin n => κ i.castSucc))) := by
  rw [sum_powersetCard_fin_succ]
  have hfirst :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        subsetRelEnt κ ν (S.map Fin.castSuccEmb)) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        subsetRelEnt (fun i => κ i.castSucc) (ν.map (fun x i => x i.castSucc)) S) := by
    apply Finset.sum_congr rfl
    intro S _
    exact (subsetRelEnt_succ κ ν hac S).1
  rw [hfirst]
  have hsecond := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S _ => (subsetRelEnt_succ κ ν hac S).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsecond
  linarith only [hsecond]


/-- Subset tensorization of relative entropy: for `1 ≤ k ≤ n`,
`∑_{|S| = k} D(ν_S ‖ μ_S) ≤ choose (n - 1) (k - 1) · D(ν ‖ μ)`. No divisibility of `n` by `k` is
needed. -/
theorem subsetRelEnt_sum_le {n : ℕ}
    (κ : Fin n → FDist Bool) (ν : FDist (Fin n → Bool))
    (hac : ∀ x, ν.p x ≠ 0 → (FDist.pi κ).p x ≠ 0)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetRelEnt κ ν S) ≤
      (Nat.choose (n - 1) (k - 1) : ℝ) * FDist.relEnt ν (FDist.pi κ) := by
  have hempty {m : ℕ} (μ : Fin m → FDist Bool) (ρ : FDist (Fin m → Bool)) :
      subsetRelEnt μ ρ ∅ = 0 := by
    have heq : (subsetWord (∅ : Finset (Fin m))) = (fun _ _ => false) := by
      funext x i
      simp [subsetWord]
    simp [subsetRelEnt, heq, FDist.map_const, FDist.relEnt_self]
  have hfull {m : ℕ} (μ : Fin m → FDist Bool) (ρ : FDist (Fin m → Bool)) :
      subsetRelEnt μ ρ Finset.univ = FDist.relEnt ρ (FDist.pi μ) := by
    have heq : (subsetWord (Finset.univ : Finset (Fin m))) = id := by
      funext x i
      simp [subsetWord]
    simp [subsetRelEnt, heq, FDist.map_id]
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases htop : k = n + 1
    · subst k
      have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
      have hp := Finset.powersetCard_self (Finset.univ : Finset (Fin (n + 1)))
      rw [hcard] at hp
      rw [hp]
      simp [hfull]
    have hkprev : k ≤ n := by omega
    let init : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x i => x i.castSucc
    have hprefix : (FDist.pi κ).map init = FDist.pi (fun i : Fin n => κ i.castSucc) := by
      have h := congrArg (fun ρ => ρ.map Prod.fst) (FDist.piFin_succ_map_init_last κ)
      rw [FDist.map_map, FDist.prod_map_fst] at h
      exact h
    have hac' := FDist.map_ac ν (FDist.pi κ) hac init
    rw [hprefix] at hac'
    cases k with
    | zero => omega
    | succ k =>
      have hs := subsetRelEnt_sum_succ k κ ν hac
      have hi := ih (fun i => κ i.castSucc) (ν.map init) hac' (k + 1) (by omega) hkprev
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.succ_sub_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Finset.powersetCard_zero, Finset.sum_singleton, hempty, add_zero] at hs hi ⊢
        dsimp [init] at hi
        linarith only [hs, hi]
      | succ k =>
        have hi' := ih (fun i => κ i.castSucc) (ν.map init) hac' (k + 1) (by omega) (by omega)
        have hn : 0 < n := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add] at hs hi hi' ⊢
        dsimp [init] at hi hi'
        nlinarith only [hs, hi, hi']
/-- Padding with `false` preserves the `L¹` distance between the laws of `x_S`. -/
theorem subsetWord_l1_eq_restrict {n : ℕ}
    (ν μ : FDist (Fin n → Bool)) (S : Finset (Fin n)) :
    (∑ y : S → Bool,
      |((ν.map (fun x => fun i : S => x i)).p y : ℝ) -
        ((μ.map (fun x => fun i : S => x i)).p y : ℝ)|) =
      ∑ x : Fin n → Bool,
        |((ν.map (subsetWord S)).p x : ℝ) - ((μ.map (subsetWord S)).p x : ℝ)| := by
  classical
  let restrict : (Fin n → Bool) → (S → Bool) := fun x i => x i
  let embed : (S → Bool) → (Fin n → Bool) :=
    fun y i => if h : i ∈ S then y ⟨i, h⟩ else false
  have hembed (ρ : FDist (Fin n → Bool)) :
      (ρ.map restrict).map embed = ρ.map (subsetWord S) := by
    rw [FDist.map_map]
    congr 1
  have hrestrict (ρ : FDist (Fin n → Bool)) :
      (ρ.map (subsetWord S)).map restrict = ρ.map restrict := by
    rw [FDist.map_map]
    congr 1
    funext x i
    simp [restrict, subsetWord, i.property]
  have h1 := FDist.tv_map_le (ν.map restrict) (μ.map restrict) embed
  rw [hembed, hembed] at h1
  have h2 := FDist.tv_map_le (ν.map (subsetWord S)) (μ.map (subsetWord S)) restrict
  rw [hrestrict, hrestrict] at h2
  dsimp [FDist.tv, restrict] at h1 h2
  linarith only [h1, h2]

/-- Lemma 8.5 of Khot–Moshkovitz for independent binary coordinates. If `Pr[E] ≥ 2^(-d)` and
`0 < k ≤ n`, then the average over `k`-subsets `S` of the `L¹` distance between the laws of `x_S`
given `E` and unconditioned is at most `√(2 ln 2 · d k / n)`. The paper's i.i.d. law is a special
case, and `k` need not divide `n`. -/
theorem lemma_8_5 {n : ℕ} (κ : Fin n → FDist Bool)
    (E : (Fin n → Bool) → Prop) [DecidablePred E] (d : ℝ)
    (hE : pow2 (-d) ≤ (FDist.pi κ).prob E)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    let ν := (FDist.pi κ).cond E
      ((FDist.pi κ).probNNReal_ne_zero_of_prob_pos E
        (lt_of_lt_of_le (pow2_pos (-d)) hE))
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ y : S → Bool,
        |((ν.map (fun x => fun i : S => x i)).p y : ℝ) -
          (((FDist.pi κ).map (fun x => fun i : S => x i)).p y : ℝ)|) / (Nat.choose n k : ℝ) ≤
      Real.sqrt (2 * Real.log 2 * d * k / n) := by
  classical
  let μ := FDist.pi κ
  have hp : 0 < μ.prob E := lt_of_lt_of_le (pow2_pos (-d)) hE
  let hne := μ.probNNReal_ne_zero_of_prob_pos E hp
  let ν := μ.cond E hne
  let L : Finset (Fin n) → ℝ := fun S =>
    ∑ x : Fin n → Bool,
      |((ν.map (subsetWord S)).p x : ℝ) - ((μ.map (subsetWord S)).p x : ℝ)|
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hL (S : Finset (Fin n)) :
      (∑ y : S → Bool, |((ν.map (fun x => fun i : S => x i)).p y : ℝ) -
        ((μ.map (fun x => fun i : S => x i)).p y : ℝ)|) = L S :=
    subsetWord_l1_eq_restrict ν μ S
  change (∑ S ∈ U, ∑ y : S → Bool,
    |((ν.map (fun x => fun i : S => x i)).p y : ℝ) -
      ((μ.map (fun x => fun i : S => x i)).p y : ℝ)|) / (Nat.choose n k : ℝ) ≤ _
  simp_rw [hL]
  have hac : ∀ x, ν.p x ≠ 0 → μ.p x ≠ 0 := FDist.cond_ac μ E hne
  have hcost : FDist.relEnt ν μ ≤ d := by
    have h := log2_inv_le_of_pow2_neg_le hp hE
    rw [← FDist.relEnt_cond_eq_log_inv μ E hne] at h
    exact h
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have hsq (S : Finset (Fin n)) :
      (L S) ^ 2 ≤ 2 * Real.log 2 * subsetRelEnt κ ν S := by
    have ha := FDist.map_ac ν μ hac (subsetWord S)
    have hb := lemma_8_4 (ν.map (subsetWord S)) (μ.map (subsetWord S)) ha
    have hd := FDist.relEnt_nonneg (ν.map (subsetWord S)) (μ.map (subsetWord S)) ha
    have h := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hb
    rw [Real.sq_sqrt (mul_nonneg hlog hd)] at h
    exact h
  have hcs : (∑ S ∈ U, L S) ^ 2 ≤ (U.card : ℝ) * ∑ S ∈ U, (L S) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := U)
      (f := fun _ => (1 : ℝ)) (g := L)
    simp at h
    exact h
  have hsum := Finset.sum_le_sum (s := U) (fun S _ => hsq S)
  rw [← Finset.mul_sum] at hsum
  have hkl := subsetRelEnt_sum_le κ ν hac k hk hkn
  have hkl' : (∑ S ∈ U, subsetRelEnt κ ν S) ≤
      (Nat.choose (n - 1) (k - 1) : ℝ) * d :=
    hkl.trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))
  have hbound : (∑ S ∈ U, L S) ^ 2 ≤
      (U.card : ℝ) * (2 * Real.log 2 * ((Nat.choose (n - 1) (k - 1) : ℝ) * d)) :=
    hcs.trans (mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_left hkl' hlog)) (Nat.cast_nonneg _))
  have hcard : U.card = Nat.choose n k := by simp [U]
  rw [hcard] at hbound
  have hN : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk hkn)
  have hC : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcountNat : n * Nat.choose (n - 1) (k - 1) = Nat.choose n k * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact h
  have hcount : (Nat.choose (n - 1) (k - 1) : ℝ) =
      (Nat.choose n k : ℝ) * k / n := by
    apply (eq_div_iff hN.ne').mpr
    have h : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (Nat.choose n k : ℝ) * k := by
      exact_mod_cast hcountNat
    nlinarith only [h]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  calc
    (∑ S ∈ U, L S) ^ 2 / (Nat.choose n k : ℝ) ^ 2 ≤
        ((Nat.choose n k : ℝ) * (2 * Real.log 2 * ((Nat.choose (n - 1) (k - 1) : ℝ) * d))) /
          (Nat.choose n k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hbound (sq_nonneg _)
    _ = 2 * Real.log 2 * d * k / n := by
      rw [hcount]
      field_simp

end UniqueGames.KhotMoshkovitz
