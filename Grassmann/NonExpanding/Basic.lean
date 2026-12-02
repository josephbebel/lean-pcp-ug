import Grassmann.Pseudorandom.Paper.GrassmannSide

/-!
# Non-optimally expanding sets in Grassmann graphs: inner product and indicators

This is the base file of the formalization of

> Irit Dinur, Subhash Khot, Guy Kindler, Dor Minzer, Muli Safra,
> *On Non-Optimally Expanding Sets in Grassmann Graphs*, ECCC TR17-094.

The paper's ambient object is a `k`-dimensional vector space `V` over `F₂`, and its
Grassmann graph `G(V, ℓ)` (Definition 2.1).  Both are defined in the `Grassmann` toolkit,
where they are also used for Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006):

* `Grassmann.GrVertex ell V`: the vertex set `[V choose ℓ]`;
* `Grassmann.GrVertex.Adjacent`: Definition 2.1's adjacency;
* `Grassmann.grDegree`, `grExpansion`, `grDensity`, `grSlice`,
  `grLocalDensity`, `GrPseudorandom`.

This component adds what the paper develops beyond TR18-006: the level decomposition of
`G(V, ℓ)` itself (`J_{≤i}`, `J_{=i}`, the eigenvalues `λ_i`, and the exact and approximate
projections), and Sections 4–7.

This file defines the inner product `⟨F, G⟩ = E_L [F[L] G[L]]` of §2.1 (`grInner`), the mean
`μ(F)` (`grMu`), `‖F‖₂²` (`grNormSq`) and indicators (`grIndicator`), and proves their
elementary properties, together with averaging bounds such as the total-variation estimate
`abs_avgOn_sub_avgOn_le`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## The inner product of §2.1

> `⟨F, G⟩ = E_{L ∈ G(V,ℓ)} [F[L] G[L]]`.
-/

section Inner

variable [Finite V]

/-- The inner product on real functions over `G(V, ℓ)` (§2.1 of the paper):
`⟨F, G⟩ = E_L [F[L] · G[L]]`. -/
def grInner (F G : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg fun L => F L * G L

@[inherit_doc] notation "⟪" F ", " G "⟫" => grInner F G

/-- The mean of a function on `G(V, ℓ)`, `μ(F) = E_L [F[L]]` (Definition 1.4 and §2.4.1 of the
paper, for functions rather than sets). -/
def grMu (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg F

/-- The squared norm `‖F‖₂² = ⟨F, F⟩`. -/
def grNormSq (F : GrVertex ell V → ℝ) : ℝ :=
  grInner F F

/-- The inner product is symmetric. -/
theorem grInner_comm (F G : GrVertex ell V → ℝ) : ⟪F, G⟫ = ⟪G, F⟫ := by
  simp [grInner, mul_comm]

/-- `‖F‖₂²` is an average of squares, hence non-negative. -/
theorem grNormSq_nonneg (F : GrVertex ell V → ℝ) : 0 ≤ grNormSq F := by
  classical
  unfold grNormSq grInner Probability.avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)

/-- Additivity in the left argument. -/
theorem grInner_add_left (F G H : GrVertex ell V → ℝ) :
    ⟪fun L => F L + G L, H⟫ = ⟪F, H⟫ + ⟪G, H⟫ := by
  classical
  unfold grInner Probability.avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun L _ => by ring

/-- Homogeneity in the left argument. -/
theorem grInner_smul_left (c : ℝ) (F G : GrVertex ell V → ℝ) :
    ⟪fun L => c * F L, G⟫ = c * ⟪F, G⟫ := by
  classical
  have hsum : ∑ L : GrVertex ell V, c * F L * G L = c * ∑ L : GrVertex ell V, F L * G L := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => by ring
  unfold grInner Probability.avg
  rw [hsum, mul_div_assoc]

/-- Additivity in the right argument, from `grInner_add_left` and symmetry. -/
theorem grInner_add_right (F G H : GrVertex ell V → ℝ) :
    ⟪F, fun L => G L + H L⟫ = ⟪F, G⟫ + ⟪F, H⟫ := by
  rw [grInner_comm, grInner_add_left, grInner_comm F G, grInner_comm F H]

/-- Homogeneity in the right argument, from `grInner_smul_left` and symmetry. -/
theorem grInner_smul_right (c : ℝ) (F G : GrVertex ell V → ℝ) :
    ⟪F, fun L => c * G L⟫ = c * ⟪F, G⟫ := by
  rw [grInner_comm, grInner_smul_left, grInner_comm F G]

/-- Subtractivity in the left argument, as `F - G = F + (-1)·G`. -/
theorem grInner_sub_left (F G H : GrVertex ell V → ℝ) :
    ⟪fun L => F L - G L, H⟫ = ⟪F, H⟫ - ⟪G, H⟫ := by
  have hsub : (fun L => F L - G L) = fun L => F L + (-1 : ℝ) * G L := by
    funext L; ring
  rw [hsub, grInner_add_left, grInner_smul_left]
  ring

/-- `⟨F, 1⟩ = μ(F)`. -/
theorem grInner_one (F : GrVertex ell V → ℝ) : ⟪F, fun _ => (1 : ℝ)⟫ = grMu F := by
  simp [grInner, grMu]

/-- `⟨F, c⟩ = c · μ(F)` for a constant `c`. -/
theorem grInner_const_right (c : ℝ) (F : GrVertex ell V → ℝ) :
    ⟪F, fun _ => c⟫ = c * grMu F := by
  have : (fun _ : GrVertex ell V => c) = fun L => c * (fun _ : GrVertex ell V => (1 : ℝ)) L := by
    funext L; ring
  rw [this, grInner_smul_right, grInner_one]

/-- The inner product is positive definite: `‖F‖₂² = 0` iff `F = 0`.  When `G(V, ℓ)` is empty
every function is `0`, so no nonemptiness hypothesis is needed. -/
theorem grNormSq_eq_zero_iff (F : GrVertex ell V → ℝ) : grNormSq F = 0 ↔ F = 0 := by
  classical
  constructor
  · intro h
    rcases isEmpty_or_nonempty (GrVertex ell V) with hempty | hne
    · funext L
      exact (IsEmpty.false L).elim
    · have hcard : 0 < Fintype.card (GrVertex ell V) := Fintype.card_pos
      have hcard' : ((Fintype.card (GrVertex ell V) : ℝ)) ≠ 0 := by
        positivity
      unfold grNormSq grInner Probability.avg at h
      have hsum : ∑ L : GrVertex ell V, F L * F L = 0 := by
        field_simp at h
        simpa [pow_two] using h
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun L _ => mul_self_nonneg (F L))).mp hsum
      funext L
      have := hzero L (Finset.mem_univ L)
      simpa using mul_self_eq_zero.mp this
  · rintro rfl
    simp [grNormSq, grInner, Probability.avg]

/-- The zero function is orthogonal to everything.  This is the base case of
`grInner_sum_left`'s induction. -/
theorem grInner_zero_left (G : GrVertex ell V → ℝ) : ⟪fun _ => (0 : ℝ), G⟫ = 0 := by
  simp [grInner, Probability.avg]

/-- The inner product is additive over finite sums in the left argument. -/
theorem grInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → GrVertex ell V → ℝ)
    (G : GrVertex ell V → ℝ) :
    ⟪fun L => ∑ i ∈ s, f i L, G⟫ = ∑ i ∈ s, ⟪f i, G⟫ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using grInner_zero_left G
  | insert a s ha ih =>
    have hfun : (fun L => ∑ i ∈ insert a s, f i L)
        = fun L => f a L + ∑ i ∈ s, f i L := by
      funext L
      rw [Finset.sum_insert ha]
    rw [hfun, grInner_add_left, ih, Finset.sum_insert ha]

/-- The inner product is additive over finite sums in the right argument. -/
theorem grInner_sum_right {ι : Type*} (s : Finset ι) (F : GrVertex ell V → ℝ)
    (g : ι → GrVertex ell V → ℝ) :
    ⟪F, fun L => ∑ i ∈ s, g i L⟫ = ∑ i ∈ s, ⟪F, g i⟫ := by
  rw [grInner_comm, grInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => grInner_comm _ _

/-- Contrapositive form: a function orthogonal to itself is `0`. -/
theorem eq_zero_of_grInner_self_eq_zero {F : GrVertex ell V → ℝ} (h : ⟪F, F⟫ = 0) :
    F = 0 :=
  (grNormSq_eq_zero_iff F).mp h

end Inner

/-! ## Indicators

The paper identifies a set of vertices with its indicator function (§1.5.1 and §3).
-/

/-- The indicator function of a set of vertices of `G(V, ℓ)`. -/
def grIndicator [Finite V] (S : Finset (GrVertex ell V)) : GrVertex ell V → ℝ :=
  fun L => if L ∈ S then 1 else 0

section IndicatorLemmas

variable [Fintype V]

/-- An indicator is idempotent: `1_S² = 1_S`.  This is what makes `‖1_S‖₂² = μ(S)`. -/
theorem grIndicator_sq (S : Finset (GrVertex ell V)) (L : GrVertex ell V) :
    grIndicator S L * grIndicator S L = grIndicator S L := by
  unfold grIndicator
  split <;> ring

/-- `μ(1_S)` is the density `μ(S)` of Definition 1.4. -/
theorem grMu_grIndicator (S : Finset (GrVertex ell V)) :
    grMu (grIndicator S) = grDensity S := by
  classical
  unfold grMu grDensity Probability.avg grIndicator
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Polarization: `‖F - G‖₂² = ‖F‖₂² - 2⟨F, G⟩ + ‖G‖₂²`. -/
theorem grNormSq_sub (F G : GrVertex ell V → ℝ) :
    grNormSq (fun L => F L - G L) = grNormSq F - 2 * ⟪F, G⟫ + grNormSq G := by
  have hsub : (fun L => F L - G L) = fun L => F L + (-1 : ℝ) * G L := by funext L; ring
  rw [hsub]
  unfold grNormSq
  rw [grInner_add_left, grInner_smul_left, grInner_add_right, grInner_add_right,
    grInner_smul_right, grInner_smul_right, grInner_comm G F]
  ring

/-- For a `0/1`-valued `F`, `‖F‖₂² = μ(F)`: squaring does nothing. -/
theorem grNormSq_eq_grMu_of_bool {F : GrVertex ell V → ℝ}
    (hbool : ∀ L, F L = 0 ∨ F L = 1) :
    grNormSq F = grMu F := by
  unfold grNormSq grInner grMu
  exact congrArg _ (funext fun L => by rcases hbool L with h | h <;> rw [h] <;> ring)

/-- For a `0/1`-valued `F`, `μ(F)` is the density of the set where `F = 1`. -/
theorem grMu_eq_grDensity_of_bool {F : GrVertex ell V → ℝ}
    (hbool : ∀ L, F L = 0 ∨ F L = 1) :
    grMu F = grDensity (Finset.univ.filter fun L => F L = 1) := by
  classical
  rw [← grMu_grIndicator]
  unfold grMu Probability.avg
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold grIndicator
  rcases hbool L with h | h <;> simp [h]

/-- Density is monotone in the set. -/
theorem grDensity_mono {S T : Finset (GrVertex ell V)} (h : S ⊆ T) :
    grDensity S ≤ grDensity T := by
  unfold grDensity
  gcongr

/-- `μ(S \ T) ≥ μ(S) - μ(T)`: the union bound in density form.  Lemma 5.3 uses it to say
that the good event `{F = 1}` minus the Markov-bad event still has mass `≥ η/2`. -/
theorem grDensity_sdiff_ge (S T : Finset (GrVertex ell V)) :
    grDensity S - grDensity T ≤ grDensity (S \ T) := by
  classical
  have hcard : S.card ≤ (S \ T).card + T.card := by
    have h := Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := T))
    have h2 : (S ∪ T).card = (S \ T).card + T.card := by
      rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint), Finset.sdiff_union_self_eq_union]
    omega
  have hcast : ((S.card : ℝ)) ≤ ((S \ T).card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard
  unfold grDensity
  rw [div_sub_div_same]
  gcongr
  linarith

/-- A Markov-type bound: if `f ≥ 0` everywhere and `f ≥ c ≥ 0` on `S`, then
`E[f] ≥ μ(S)·c`.  This is the averaging step behind Claims 5.4 and 6.4. -/
theorem grDensity_mul_le_avg {S : Finset (GrVertex ell V)} {f : GrVertex ell V → ℝ} {c : ℝ}
    (hf : ∀ L, 0 ≤ f L) (hS : ∀ L ∈ S, c ≤ f L) :
    grDensity S * c ≤ Probability.avg f := by
  classical
  have key : (S.card : ℝ) * c ≤ ∑ L : GrVertex ell V, f L := by
    calc (S.card : ℝ) * c = ∑ _L ∈ S, c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ L ∈ S, f L := Finset.sum_le_sum hS
      _ ≤ ∑ L : GrVertex ell V, f L :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun L _ _ => hf L
  unfold grDensity Probability.avg
  rw [div_mul_eq_mul_div]
  gcongr

/-- A uniformly bounded function has uniformly bounded averages over any `Finset`; for the
empty set `avgOn ∅ = 0`. -/
theorem abs_avgOn_le {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) : |Probability.avgOn s f| ≤ M := by
  classical
  unfold Probability.avgOn
  split_ifs with hcard
  · simpa using hM0
  · have hpos : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hcard
      exact_mod_cast this
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum fun x _ => hM x
      _ = M * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The same bound, needing control only on the index set. -/
theorem abs_avgOn_le_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ s, |f x| ≤ M) : |Probability.avgOn s f| ≤ M := by
  classical
  unfold Probability.avgOn
  split_ifs with hcard
  · simpa using hM0
  · have hpos : (0 : ℝ) < (s.card : ℝ) := by
      have h : 0 < s.card := Nat.pos_of_ne_zero hcard
      exact_mod_cast h
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hM
      _ = M * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Averaging commutes with subtracting a constant, on a nonempty index set. -/
theorem avgOn_sub_const {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    Probability.avgOn s (fun x => f x - c) = Probability.avgOn s f - c := by
  classical
  have hcard : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have hposR : ((s.card : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  unfold Probability.avgOn
  rw [dite_eq_right hcard, dite_eq_right hcard, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-! ### Total variation between a conditional and an unconditional average

Appendix A's Lemmas A.2 and A.4, and §5.1's Lemma 5.1, all compare an average over a
*conditioned* family `A` with the average over the ambient family `B ⊇ A`.  The comparison
is the elementary total-variation estimate below: if the two differ only on `B \ A`, the
averages differ by at most `2·(|B\A|/|B|)·‖g‖_∞`.
-/

/-- **The total-variation bound.**  For `A ⊆ B` with `A` nonempty,
`|E_A[g] - E_B[g]| ≤ 2·(|B\A|/|B|)·M` whenever `|g| ≤ M`.

Both halves of the splitting `E_A[g] - E_B[g] = (|B\A|/|B|)·E_A[g] - (1/|B|)∑_{B\A} g`
are bounded by `(|B\A|/|B|)·M`. -/
theorem abs_avgOn_sub_avgOn_le {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hA : A.Nonempty) {g : α → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    |Probability.avgOn A g - Probability.avgOn B g| ≤ 2 * (((B \ A).card : ℝ) / (B.card : ℝ)) * M := by
  classical
  obtain ⟨x0, hx0⟩ := hA
  have hAne : A.Nonempty := ⟨x0, hx0⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x0)
  have hane : A.card ≠ 0 := Finset.card_ne_zero.mpr hAne
  have hbne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hAne.mono hAB)
  have ha : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hane)
  have hb : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbne)
  have hd0 : (0 : ℝ) ≤ ((B \ A).card : ℝ) := Nat.cast_nonneg _
  have hbd : (B.card : ℝ) = (A.card : ℝ) + ((B \ A).card : ℝ) := by
    have h : (B \ A).card = B.card - (A ∩ B).card := Finset.card_sdiff
    rw [Finset.inter_eq_left.mpr hAB] at h
    have hle := Finset.card_le_card hAB
    have hnat : B.card = A.card + (B \ A).card := by omega
    exact_mod_cast hnat
  have hsb : ∑ x ∈ B, g x = ∑ x ∈ B \ A, g x + ∑ x ∈ A, g x := (Finset.sum_sdiff hAB).symm
  have hSA : |∑ x ∈ A, g x| ≤ (A.card : ℝ) * M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ x ∈ A, |g x| ≤ ∑ _x ∈ A, M := Finset.sum_le_sum fun x _ => hM x
      _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSD : |∑ x ∈ B \ A, g x| ≤ ((B \ A).card : ℝ) * M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ x ∈ B \ A, |g x| ≤ ∑ _x ∈ B \ A, M := Finset.sum_le_sum fun x _ => hM x
      _ = ((B \ A).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold Probability.avgOn
  rw [dite_eq_right hane, dite_eq_right hbne]
  have key : (∑ x ∈ A, g x) / (A.card : ℝ) - (∑ x ∈ B, g x) / (B.card : ℝ)
      = (((B \ A).card : ℝ) / (B.card : ℝ)) * ((∑ x ∈ A, g x) / (A.card : ℝ))
        - (∑ x ∈ B \ A, g x) / (B.card : ℝ) := by
    rw [hsb, hbd]
    field_simp
    ring
  rw [key]
  have h1 : |(((B \ A).card : ℝ) / (B.card : ℝ)) * ((∑ x ∈ A, g x) / (A.card : ℝ))|
      ≤ (((B \ A).card : ℝ) / (B.card : ℝ)) * M := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hd0 (le_of_lt hb))]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hd0 (le_of_lt hb))
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith [hSA]
  have h2 : |(∑ x ∈ B \ A, g x) / (B.card : ℝ)|
      ≤ (((B \ A).card : ℝ) / (B.card : ℝ)) * M := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    have : (((B \ A).card : ℝ) / (B.card : ℝ)) * M * (B.card : ℝ)
        = ((B \ A).card : ℝ) * M := by field_simp
    rw [this]
    exact hSD
  calc |(((B \ A).card : ℝ) / (B.card : ℝ)) * ((∑ x ∈ A, g x) / (A.card : ℝ))
          - (∑ x ∈ B \ A, g x) / (B.card : ℝ)|
      ≤ |(((B \ A).card : ℝ) / (B.card : ℝ)) * ((∑ x ∈ A, g x) / (A.card : ℝ))|
        + |(∑ x ∈ B \ A, g x) / (B.card : ℝ)| := abs_sub _ _
    _ ≤ (((B \ A).card : ℝ) / (B.card : ℝ)) * M
        + (((B \ A).card : ℝ) / (B.card : ℝ)) * M := add_le_add h1 h2
    _ = 2 * (((B \ A).card : ℝ) / (B.card : ℝ)) * M := by ring

/-- The same for the average over the whole (finite) type. -/
theorem abs_avg_le {α : Type*} [Fintype α] {f : α → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) : |Probability.avg f| ≤ M := by
  classical
  unfold Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · rw [h0]
    simpa using hM0
  · have hposR : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hposR, div_le_iff₀ hposR]
    calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : α, M := Finset.sum_le_sum fun x _ => hM x
      _ = M * (Fintype.card α : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- For an indicator, the second moment is the density: `‖1_S‖₂² = μ(S)` (the identity
`‖F‖₂² = δ` used in §3.1 of the paper). -/
theorem grNormSq_grIndicator (S : Finset (GrVertex ell V)) :
    grNormSq (grIndicator S) = grDensity S := by
  unfold grNormSq grInner
  rw [← grMu_grIndicator (ell := ell) S]
  simp only [grMu]
  exact congrArg _ (funext fun L => grIndicator_sq S L)

end IndicatorLemmas

end Grassmann.NonExpanding
