import UniqueGames.AKKSTV.Section2.Lemma22

/-!
# The rounding procedure and Corollary 2.3

Reference: Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi, *Unique Games on Expanding Constraint
Graphs are Easy*, §2.2–2.3.

The rounding `𝓡` of AKKSTV §2.2 is:

1. pick a uniformly random vertex `u`;
2. pick a label `i` with probability `‖uᵢ‖²`;
3. output `Λ(v) = σ_{uv}(i)` for every `v`, where `σ_{uv}` is the maximum-weight matching.

`roundedValue` is its expected value.  Since the procedure ranges over only `|V| · |Lab|` choices,
derandomization is immediate: `exists_labeling_ge_roundedValue`.

`corollary_2_3` (local correlation ⟹ global correlation) is also proved here, from Lemma 2.2's
low-distortion embedding (`lemma_2_2`, the tensoring trick `V_u = k^{-1/2} ∑ᵢ ‖uᵢ‖ ūᵢ^{⊗t}`)
together with the expansion hypothesis.

Lemma 2.1 and Theorem 2.4 are in `UniqueGames.AKKSTV.Section2.Lemma21`.
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

universe u v w

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [DecidableEq Lab] [Nonempty Lab] [Nonempty V]

/-- The labeling produced by the rounding when the random choice is the pair `(u, i)`. -/
def roundedLabeling (L : VectorLabeling V Lab H) (u : V) (i : Lab) : V → Lab :=
  fun v => L.bestPerm u v i

/-- The probability that the rounding makes the choice `(u, i)`: uniform over vertices, then
`‖uᵢ‖²` over labels. -/
def roundWeight (L : VectorLabeling V Lab H) (u : V) (i : Lab) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ‖L.vec u i‖ ^ 2

omit [DecidableEq Lab] [Nonempty Lab] in
theorem roundWeight_nonneg (L : VectorLabeling V Lab H) (u : V) (i : Lab) :
    0 ≤ roundWeight L u i := by
  unfold roundWeight
  positivity

omit [DecidableEq Lab] [Nonempty Lab] in
theorem sum_roundWeight (L : VectorLabeling V Lab H) :
    ∑ u : V, ∑ i : Lab, roundWeight L u i = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hrow : ∀ u : V, ∑ i : Lab, roundWeight L u i = 1 / (Fintype.card V : ℝ) := by
    intro u
    unfold roundWeight
    rw [← Finset.mul_sum, L.unit u, mul_one]
  rw [Finset.sum_congr rfl (fun u _ => hrow u), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  field_simp

namespace UGInstance

variable (U : UGInstance V Lab) (L : VectorLabeling V Lab H)

/-- **The expected value of the rounding procedure `𝓡`** of AKKSTV §2.2. -/
def roundedValue : ℝ :=
  ∑ u : V, ∑ i : Lab, roundWeight L u i * U.value (roundedLabeling L u i)

/-- **Derandomization.**  Some fixed choice of `(u, i)` does at least as well as the average, so
the rounding's guarantee is achieved by an explicit labeling.  (The paper notes this is trivial
since there are only `n · k` choices.) -/
theorem exists_labeling_ge_roundedValue :
    ∃ Λ : V → Lab, U.roundedValue L ≤ U.value Λ := by
  classical
  -- The maximum of `value` over the `|V| · |Lab|` candidate labelings.
  set cand : Finset ℝ :=
    (Finset.univ : Finset (V × Lab)).image
      (fun p => U.value (roundedLabeling L p.1 p.2)) with hcand
  have hne : cand.Nonempty := by
    rw [hcand, Finset.image_nonempty]
    exact Finset.univ_nonempty
  set M : ℝ := cand.max' hne with hM
  have hMmem : M ∈ cand := Finset.max'_mem _ hne
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hMmem
  refine ⟨roundedLabeling L p.1 p.2, ?_⟩
  rw [hp]
  -- The average is at most the maximum.
  have hle : ∀ u : V, ∀ i : Lab,
      roundWeight L u i * U.value (roundedLabeling L u i) ≤ roundWeight L u i * M := by
    intro u i
    refine mul_le_mul_of_nonneg_left ?_ (roundWeight_nonneg L u i)
    rw [hM]
    refine Finset.le_max' cand _ ?_
    rw [hcand]
    exact Finset.mem_image.mpr ⟨(u, i), Finset.mem_univ _, rfl⟩
  calc
    U.roundedValue L ≤ ∑ u : V, ∑ i : Lab, roundWeight L u i * M :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ => hle u i
    _ = (∑ u : V, ∑ i : Lab, roundWeight L u i) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_roundWeight L, one_mul]

/-! AKKSTV Lemma 2.1 is proved in `UniqueGames.AKKSTV.Section2.Lemma21`
(`lemma_2_1_of_regular`), together with `theorem_2_4`. -/

end UGInstance

/-! ## From a low-distortion embedding to Corollary 2.3 -/

/-- The averaging step of AKKSTV Corollary 2.3: if a coordinate profile `W` satisfies the two
distortion bounds of Lemma 2.2, `sqd (W u) (W v) ≤ 2tρ(u,v)` and `ρ(u,v) ≤ sqd (W u) (W v)/2 + K`
for all `u, v`, then under the spectral-gap hypothesis `E_{u,v}[ρ(u,v)] ≤ tη/λ + K`.  It is
stated for an arbitrary profile, independently of the tensoring construction. -/
theorem globalRho_le_of_embedding {V Lab H : Type*} [Fintype V] [Fintype Lab]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
    (U : UGInstance V Lab) (L : VectorLabeling V Lab H) {lam : ℝ} (hlam : 0 < lam)
    (hgap : HasScalarSpectralGap U lam) {Φ : Type} [Fintype Φ] (W : V → Φ → ℝ) (t : ℕ) (K : ℝ)
    (h8 : ∀ u v : V, sqd (W u) (W v) ≤ 2 * t * L.rho u v)
    (h9 : ∀ u v : V, L.rho u v ≤ sqd (W u) (W v) / 2 + K) :
    globalRho L ≤ t * U.sdpDefect L / lam + K := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNN : (0 : ℝ) < (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := mul_pos hN hN
  set N := ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) with hNdef
  set S := ∑ u : V, ∑ v : V, sqd (W u) (W v) with hSdef
  -- The edge average of the profile's energy is at most `2t·η`.
  have hedge : (∑ e : V × V, (U.edges.p e : ℝ) * sqd (W e.1) (W e.2)) ≤
      2 * t * U.sdpDefect L := by
    have h1 : ∀ e : V × V, (U.edges.p e : ℝ) * sqd (W e.1) (W e.2) ≤
        (U.edges.p e : ℝ) * (2 * t * L.rho e.1 e.2) :=
      fun e => mul_le_mul_of_nonneg_left (h8 e.1 e.2) (by positivity)
    refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
    have h2 : (∑ e : V × V, (U.edges.p e : ℝ) * (2 * t * L.rho e.1 e.2))
        = 2 * t * U.edgeRho L := by
      unfold UGInstance.edgeRho
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h2]
    have h3 := U.edgeRho_le_sdpDefect L
    have h4 : (0 : ℝ) ≤ 2 * t := by positivity
    nlinarith
  -- The expansion hypothesis, applied to the profile.
  have hgap' := hgap.coords W
  have hS : S / N ≤ 2 * t * U.sdpDefect L / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [hgap', hedge]
  -- The global average of `ρ` is controlled by the profile's global energy.
  have hsum : (∑ u : V, ∑ v : V, L.rho u v) ≤ S / 2 + N * K := by
    have e1 : ∀ u : V, (∑ v : V, (sqd (W u) (W v) / 2 + K))
        = (∑ v : V, sqd (W u) (W v)) / 2 + (Fintype.card V : ℝ) * K := by
      intro u
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    calc (∑ u : V, ∑ v : V, L.rho u v)
        ≤ ∑ u : V, ∑ v : V, (sqd (W u) (W v) / 2 + K) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h9 u v
      _ = S / 2 + N * K := by
          rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_add_distrib, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSdef, hNdef]
          ring
  have hglob : globalRho L ≤ S / N / 2 + K := by
    unfold globalRho
    rw [← hNdef, div_le_iff₀ hNN]
    have hrw : (S / N / 2 + K) * N = S / 2 + N * K := by field_simp
    rw [hrw]
    exact hsum
  have hηnn : 0 ≤ U.sdpDefect L := U.sdpDefect_nonneg L
  have htnn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hdiv : 0 ≤ (t : ℝ) * U.sdpDefect L / lam := by positivity
  have hhalf : 2 * (t : ℝ) * U.sdpDefect L / lam = 2 * ((t : ℝ) * U.sdpDefect L / lam) := by
    ring
  rw [hhalf] at hS
  linarith

/-- **AKKSTV Corollary 2.3 (Local correlation ⟹ global correlation).**

`E_{u,v ∈ V}[ρ(u,v)] ≤ 2tη/λ + O(2^{−t/2})`, for every positive even integer `t`.

The proof combines the spectral-gap characterization (`HasScalarSpectralGap`) with Lemma 2.2, the
low-distortion embedding `ρ(u,v) ≍ ‖V_u − V_v‖²` obtained from the tensoring trick
`V_u = k^{−1/2} ∑ᵢ ‖uᵢ‖ ūᵢ^{⊗t}`, via `globalRho_le_of_embedding`.

The constant hidden in `O(2^{−t/2})` is absolute: `∃ C` stands outside the quantifiers over the
instance, the labeling, the spectral gap and `t`, so `C` depends on none of them.  The constant
obtained here is `C = 2`. -/
theorem corollary_2_3 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type u} {Lab : Type v} {H : Type w} [Fintype V] [Fintype Lab]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
        (U : UGInstance V Lab) (L : VectorLabeling V Lab H) {lam : ℝ},
        0 < lam → HasScalarSpectralGap U lam →
        ∀ t : ℕ, 0 < t → Even t →
          globalRho L ≤ 2 * t * U.sdpDefect L / lam + C * (2 : ℝ) ^ (-(t : ℝ) / 2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro V Lab H _ _ _ _ _ _ _ U L lam hlam hgap t ht hteven
  obtain ⟨k, hk⟩ := hteven
  obtain ⟨m, hm⟩ : ∃ m, t = 2 * (m + 1) := ⟨k - 1, by omega⟩
  obtain ⟨D, W, hW⟩ := lemma_2_2 L m t hm
  have hcore := globalRho_le_of_embedding U L hlam hgap W t (2 * (1 / 2 : ℝ) ^ (m + 1))
    (fun u v => (hW u v).1) (fun u v => (hW u v).2)
  have hexp : (2 : ℝ) ^ (-(t : ℝ) / 2) = (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 : (-(t : ℝ) / 2) = -(((m + 1 : ℕ) : ℝ)) := by
      rw [hm]
      push_cast
      ring
    rw [h1, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [hexp]
  have hηnn : 0 ≤ U.sdpDefect L := U.sdpDefect_nonneg L
  have hpos : 0 ≤ (t : ℝ) * U.sdpDefect L / lam := by positivity
  have hdouble : 2 * (t : ℝ) * U.sdpDefect L / lam = 2 * ((t : ℝ) * U.sdpDefect L / lam) := by
    ring
  rw [hdouble]
  linarith

end

end UniqueGames.AKKSTV
