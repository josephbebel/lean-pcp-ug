import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
namespace Slice
open Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Eigenspace dimensions by dimension counting

Dimension-counting arguments for the eigenspaces `Edeg n m d` of the Johnson walk, using the
multiplicities `mult_J` and the eigenspace dimensions from `Slice.Johnson.Spectrum`
(`johnson_adjacency_eigenspace_dim`): the eigenspaces `Edeg d` for `d ≤ JD n m` span the whole
space, every eigenvalue is one of the `λ_d` (`johnson_eigenvalue_containment`),
`Edeg 1 = degreeSubspace 1` (`Edeg_one_eq_degreeSubspace_spectral`), and the general formula
`dim Edeg d = C(m,d) - C(m,d-1)` for `d ≤ min(k, m-k)`. The file ends with structural lemmas
on orthogonal decompositions with respect to invariant subspaces of the self-adjoint Markov
operator.
-/

/-- The dimension of `Edeg n m d` is the Johnson multiplicity `mult_J n d` for `d ≤ JD n m`,
obtained from the eigenspace dimension theorem `johnson_adjacency_eigenspace_dim` rather than
from the linear independence of monomials. -/
lemma finrank_Edeg_from_spectrum (n m d : ℕ) [DecidableEq (Fin n)]
    (hm : 0 < m) (hmn : m < n) (hd : d ≤ JD n m) :
    Module.finrank ℝ (Edeg n m d) = mult_J n d := by
  rw [← Jdeg_eq_Edeg n m d hm hmn]
  exact johnson_adjacency_eigenspace_dim n m d hm hmn hd

/-- For `0 < m < n` and `d ≤ JD n m`, `finrank (Edeg n m d) = C(n, d) - C(n, d - 1)`, the term
`C(n, d - 1)` being omitted for `d = 0`. -/
lemma finrank_Edeg_spectral (n m d : ℕ) [DecidableEq (Fin n)]
    (hm : 0 < m) (hmn : m < n) (hd : d ≤ JD n m) :
    Module.finrank ℝ (Edeg n m d) =
      Nat.choose n d - (if d = 0 then 0 else Nat.choose n (d - 1)) := by
  rw [finrank_Edeg_from_spectrum n m d hm hmn hd]
  unfold mult_J
  rfl

/-- `mult_J n 0 = 1`, the dimension of the constant eigenspace. -/
lemma mult_J_zero (n : ℕ) : mult_J n 0 = 1 := by
  unfold mult_J
  simp [Nat.choose_zero_right]

/-- `mult_J n 1 = n - 1`, the dimension of the degree-one eigenspace. -/
lemma mult_J_one (n : ℕ) : mult_J n 1 = n - 1 := by
  unfold mult_J
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_one_right]

/-- For `2k ≤ n`, `∑_{d ≤ k} mult_J n d = C(n, k)`: the sum telescopes, using
`C(n, d) ≤ C(n, d + 1)` for `d < n/2`. -/
lemma mult_J_sum_aux (n k : ℕ) (hk : 2 * k ≤ n) :
    ∑ d ∈ Finset.range (k + 1), mult_J n d = Nat.choose n k := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, mult_J_zero, Nat.choose_zero_right]
  | succ k' ih =>
    have hk' : 2 * k' ≤ n := by omega
    rw [Finset.sum_range_succ, ih hk']
    -- mult_J n (k'+1) = C(n, k'+1) - C(n, k')
    unfold mult_J
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    -- `C(n, k') ≤ C(n, k' + 1)` since `k' < n/2`
    have h_mono : Nat.choose n k' ≤ Nat.choose n (k' + 1) := by
      apply Nat.choose_le_succ_of_lt_half_left
      omega
    omega

/-- **Telescoping sum identity for eigenspace multiplicities.**

For the Johnson graph J(n,m), the sum of multiplicities mult_J n d for d = 0,...,JD
equals the total dimension Nat.choose n m.

This is a telescoping sum:
  mult_J n 0 + mult_J n 1 + ... + mult_J n k
= C(n,0) + [C(n,1) - C(n,0)] + [C(n,2) - C(n,1)] + ... + [C(n,k) - C(n,k-1)]
= C(n,k)

When k = JD n m = min(m, n-m), we get C(n, JD) = C(n, min(m, n-m)) = C(n, m)
by the symmetry of binomial coefficients. -/
lemma mult_J_sum (n m : ℕ) (hmn : m ≤ n) :
    ∑ d ∈ Finset.range (JD n m + 1), mult_J n d = Nat.choose n m := by
  -- JD n m = min m (n - m) ≤ n/2
  have hJD_half : 2 * JD n m ≤ n := by
    unfold JD
    simp only [Nat.min_def]
    split_ifs with h <;> omega
  rw [mult_J_sum_aux n (JD n m) hJD_half]
  -- `C(n, JD n m) = C(n, m)`, since `JD n m = min m (n - m)`
  unfold JD
  simp only [Nat.min_def]
  split_ifs with h
  · -- m ≤ n - m, so JD = m
    rfl
  · -- m > n - m, so JD = n - m
    -- C(n, n-m) = C(n, m) by symmetry
    exact Nat.choose_symm hmn

/-- For `m < n` and distinct `d₁, d₂ ≤ JD n m`, `Edeg n m d₁ ⊓ Edeg n m d₂ = ⊥`, since the
eigenvalues `λ_{d₁}` and `λ_{d₂}` differ (`lambdaDeg_injective`). -/
lemma Edeg_disjoint (n m d₁ d₂ : ℕ) [DecidableEq (Fin n)]
    (hmn : m < n)
    (hd₁ : d₁ ≤ JD n m) (hd₂ : d₂ ≤ JD n m)
    (h_ne : d₁ ≠ d₂) :
    Edeg n m d₁ ⊓ Edeg n m d₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_inf] at hf
  obtain ⟨hf₁, hf₂⟩ := hf
  rw [Edeg, Module.End.mem_eigenspace_iff] at hf₁ hf₂
  have h_eq : lambdaDeg n m d₁ • f = lambdaDeg n m d₂ • f := by
    rw [← hf₁, ← hf₂]
  have h_sub : (lambdaDeg n m d₁ - lambdaDeg n m d₂) • f = 0 := by
    rw [sub_smul, h_eq, sub_self]
  have h_lambda_ne : lambdaDeg n m d₁ ≠ lambdaDeg n m d₂ := by
    intro heq
    have := lambdaDeg_injective n m hmn d₁ d₂ hd₁ hd₂ heq
    exact h_ne this
  have h_coeff_ne : lambdaDeg n m d₁ - lambdaDeg n m d₂ ≠ 0 := sub_ne_zero.mpr h_lambda_ne
  exact (smul_eq_zero.mp h_sub).resolve_left h_coeff_ne

/-- For `m < n`, if `a ∉ s` and `a` and every element of `s` are at most `JD n m`, then `Edeg a`
is disjoint from `⨆ i ∈ s, Edeg i`. This follows from the independence of the eigenspaces of
`markovOpLinear` (`Module.End.eigenspaces_iSupIndep`). -/
lemma disjoint_Edeg_biSup (n m : ℕ) [DecidableEq (Fin n)]
    (hmn : m < n) (a : ℕ) (s : Finset ℕ) (ha_bound : a ≤ JD n m)
    (hs_bound : ∀ i ∈ s, i ≤ JD n m) (ha : a ∉ s) :
    Disjoint (Edeg n m a) (⨆ i ∈ s, Edeg n m i) := by
  -- eigenspaces of `markovOpLinear` for distinct eigenvalues are independent
  let T : Module.End ℝ (Slice n m → ℝ) := @markovOpLinear n m _
  have h_indep := Module.End.eigenspaces_iSupIndep T
  have h_a_disj : Disjoint (Module.End.eigenspace T (lambdaDeg n m a))
      (⨆ μ ∈ {ν : ℝ | ν ≠ lambdaDeg n m a}, Module.End.eigenspace T μ) := by
    rw [iSupIndep_def] at h_indep
    exact h_indep (lambdaDeg n m a)
  have h_le : (⨆ i ∈ s, Edeg n m i) ≤
      (⨆ μ ∈ {ν : ℝ | ν ≠ lambdaDeg n m a}, Module.End.eigenspace T μ) := by
    apply iSup₂_le
    intro i hi
    have hne : i ≠ a := fun heq => ha (heq ▸ hi)
    have h_lambda_ne : lambdaDeg n m i ≠ lambdaDeg n m a := by
      intro heq
      have := lambdaDeg_injective n m hmn i a (hs_bound i hi) ha_bound heq
      exact hne this
    apply le_iSup₂_of_le (lambdaDeg n m i) h_lambda_ne
    rfl
  exact Disjoint.mono_right h_le h_a_disj

/-- For `m < n` and a finset `s` of degrees at most `JD n m`,
`finrank (⨆ i ∈ s, Edeg n m i) = ∑ i ∈ s, finrank (Edeg n m i)`.

The proof is by induction on `s`, using `disjoint_Edeg_biSup` and
`Submodule.finrank_sup_add_finrank_inf_eq`. -/
lemma finrank_biSup_eq_sum_of_disjoint (n m : ℕ) [DecidableEq (Fin n)]
    (hmn : m < n) (s : Finset ℕ)
    (hs_bound : ∀ i ∈ s, i ≤ JD n m)
    (h_disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Edeg n m i) (Edeg n m j)) :
    Module.finrank ℝ (⨆ i ∈ s, Edeg n m i : Submodule ℝ (Slice n m → ℝ)) =
      ∑ i ∈ s, Module.finrank ℝ (Edeg n m i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h_empty : (⨆ i ∈ (∅ : Finset ℕ), Edeg n m i) = ⊥ := by simp
    rw [h_empty, finrank_bot]
  | insert a s' ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hs'_bound : ∀ i ∈ s', i ≤ JD n m := by
      intro i hi; exact hs_bound i (Finset.mem_insert_of_mem hi)
    have ha_bound : a ≤ JD n m := hs_bound a (Finset.mem_insert_self a s')
    have h_disjoint' : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → Disjoint (Edeg n m i) (Edeg n m j) := by
      intro i hi j hj hij
      exact h_disjoint i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    specialize ih hs'_bound h_disjoint'
    have h_disj_sup : Disjoint (Edeg n m a) (⨆ i ∈ s', Edeg n m i) := by
      exact disjoint_Edeg_biSup n m hmn a s' ha_bound hs'_bound ha
    -- `finrank (A ⊔ B) + finrank (A ⊓ B) = finrank A + finrank B`, and here `A ⊓ B = ⊥`
    have h_inf_bot : Edeg n m a ⊓ (⨆ i ∈ s', Edeg n m i) = ⊥ := disjoint_iff.mp h_disj_sup
    have h_sum := Submodule.finrank_sup_add_finrank_inf_eq (Edeg n m a) (⨆ i ∈ s', Edeg n m i)
    rw [h_inf_bot, finrank_bot, add_zero] at h_sum
    rw [h_sum, ih]

/-- For `0 < m < n`, the eigenspaces `Edeg d`, `d ≤ JD n m`, span the whole space.

By dimension counting: `dim (Edeg d) = mult_J n d` (`finrank_Edeg_from_spectrum`),
`∑_{d ≤ JD} mult_J n d = C(n, m)` (`mult_J_sum`), and the `Edeg d` are pairwise disjoint
(`Edeg_disjoint`), so `dim (⨆ Edeg d) = C(n, m) = dim V`. -/
lemma Edeg_sup_eq_top (n m : ℕ) [DecidableEq (Fin n)]
    (hm0 : 0 < m) (hmn : m < n) :
    ⨆ d ∈ Finset.range (JD n m + 1), Edeg n m d = ⊤ := by
  -- Dimension count: the dimensions of the `Edeg d` add up to `dim V = C(n, m)`
  apply Submodule.eq_top_of_finrank_eq

  -- Step 1: `dim V = C(n, m)`
  have h_full_dim : Module.finrank ℝ (Slice n m → ℝ) = Nat.choose n m := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact Slice.card

  -- Step 2: `∑_{d ≤ JD} dim (Edeg d) = C(n, m)`
  have h_sum_dims : ∑ d ∈ Finset.range (JD n m + 1), Module.finrank ℝ (Edeg n m d) =
      Nat.choose n m := by
    have h_each : ∀ d ∈ Finset.range (JD n m + 1), Module.finrank ℝ (Edeg n m d) = mult_J n d := by
      intro d hd
      rw [Finset.mem_range] at hd
      exact finrank_Edeg_from_spectrum n m d hm0 hmn (Nat.lt_succ_iff.mp hd)
    rw [Finset.sum_congr rfl h_each]
    exact mult_J_sum n m (le_of_lt hmn)

  -- Step 3: the `Edeg d` are pairwise disjoint
  have h_disjoint : ∀ d₁ ∈ Finset.range (JD n m + 1), ∀ d₂ ∈ Finset.range (JD n m + 1),
      d₁ ≠ d₂ → Disjoint (Edeg n m d₁) (Edeg n m d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_range] at hd₁ hd₂
    have := _root_.Slice.Edeg_disjoint n m d₁ d₂ hmn
      (Nat.lt_succ_iff.mp hd₁) (Nat.lt_succ_iff.mp hd₂) hne
    exact disjoint_iff.mpr this

  -- Step 4: the dimension of their supremum is the sum of their dimensions
  have hs_bound : ∀ i ∈ Finset.range (JD n m + 1), i ≤ JD n m := by
    intro i hi; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h_finrank_sup := finrank_biSup_eq_sum_of_disjoint n m hmn
    (Finset.range (JD n m + 1)) hs_bound h_disjoint

  rw [h_finrank_sup, h_sum_dims, h_full_dim]

/-!
## Eigenvalue containment via dimension counting

Every eigenvalue of the Markov operator is one of the Johnson eigenvalues `λ_d` for
`d ≤ JD n m`: the eigenspaces `Edeg d` span the whole space (`Edeg_sup_eq_top`), and an
eigenspace for any other eigenvalue is independent of all of them.
-/

/-- **Eigenvalue containment for the Johnson walk.**

For `0 < m < n`, every eigenvalue `μ` of `markovOpLinear` on `Slice n m` equals
`λ_d = lambdaDeg n m d` for some `d ≤ JD n m`.

If `μ` differs from every `λ_d`, the `μ`-eigenspace is independent of `⨆ d, Edeg d`
(`Module.End.eigenspaces_iSupIndep`), which is the whole space by `Edeg_sup_eq_top`; so the
`μ`-eigenspace is `⊥`, contradicting the existence of an eigenvector. -/
lemma johnson_eigenvalue_containment
    (n m : ℕ) [DecidableEq (Fin n)]
    (hm0 : 0 < m) (hmn : m < n)
    (μ : ℝ) (hμ : Module.End.HasEigenvalue (@markovOpLinear n m _) μ) :
    ∃ d : ℕ, d ≤ JD n m ∧ μ = lambdaDeg n m d := by

  -- an eigenvector `f` for `μ`
  obtain ⟨f, hf_mem, hf_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hf_eigen : markovOpLinear f = μ • f := Module.End.mem_eigenspace_iff.mp hf_mem

  have hf_in_eigenspace : f ∈ Module.End.eigenspace markovOpLinear μ := hf_mem

  -- suppose `μ ≠ lambdaDeg n m d` for every `d ≤ JD n m`
  by_contra h_not_johnson
  push Not at h_not_johnson

  -- the `μ`-eigenspace meets each `Edeg d` trivially, since `μ ≠ lambdaDeg d`

  have h_disjoint_all : ∀ d, d ≤ JD n m →
      Module.End.eigenspace markovOpLinear μ ⊓ Edeg n m d = ⊥ := by
    intro d hd
    rw [Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_inf] at hg
    obtain ⟨hg_mu, hg_d⟩ := hg
    rw [Module.End.mem_eigenspace_iff] at hg_mu
    rw [Edeg, Module.End.mem_eigenspace_iff] at hg_d
    have h_eq : μ • g = lambdaDeg n m d • g := by rw [← hg_mu, ← hg_d]
    have h_sub : (μ - lambdaDeg n m d) • g = 0 := by rw [sub_smul, h_eq, sub_self]
    have h_ne : μ ≠ lambdaDeg n m d := h_not_johnson d hd
    have h_coeff_ne : μ - lambdaDeg n m d ≠ 0 := sub_ne_zero.mpr h_ne
    exact (smul_eq_zero.mp h_sub).resolve_left h_coeff_ne

  -- the `Edeg d` span the whole space (`Edeg_sup_eq_top`)
  have h_Edeg_span : ⨆ d ∈ Finset.range (JD n m + 1), Edeg n m d = ⊤ :=
    Edeg_sup_eq_top n m hm0 hmn

  -- Eigenspaces are independent, so `eigenspace μ` is
  -- disjoint from `⨆_{ν ≠ μ} eigenspace ν`. Since `μ ≠ lambdaDeg d` for all `d`,
  -- `⨆ Edeg d ≤ ⨆_{ν ≠ μ} eigenspace ν`, giving disjointness.
  have h_disjoint_sup : Module.End.eigenspace markovOpLinear μ ⊓
      (⨆ d ∈ Finset.range (JD n m + 1), Edeg n m d) = ⊥ := by
    -- We use the explicit operator type to help Lean infer the DecidableEq instance
    let T : Module.End ℝ (Slice n m → ℝ) := @markovOpLinear n m _
    have h_indep := Module.End.eigenspaces_iSupIndep T
    have h_disj_other : Disjoint (Module.End.eigenspace T μ)
        (⨆ (ν : ℝ) (_ : ν ≠ μ), Module.End.eigenspace T ν) := by
      rw [iSupIndep_def] at h_indep
      exact h_indep μ

    have h_sub : (⨆ d ∈ Finset.range (JD n m + 1), Edeg n m d) ≤
        ⨆ (ν : ℝ) (_ : ν ≠ μ), Module.End.eigenspace T ν := by
      apply iSup_le
      intro d
      apply iSup_le
      intro hd
      have hd' : d ≤ JD n m := Finset.mem_range_succ_iff.mp hd
      have h_ne : μ ≠ lambdaDeg n m d := h_not_johnson d hd'
      rw [Edeg]
      apply le_iSup_of_le (lambdaDeg n m d)
      apply le_iSup_of_le h_ne.symm
      exact le_refl _

    exact (h_disj_other.mono_right h_sub).eq_bot

  -- hence `eigenspace μ = ⊥`
  rw [h_Edeg_span] at h_disjoint_sup
  rw [inf_top_eq] at h_disjoint_sup

  -- which contradicts `f ≠ 0`
  have hf_zero : f = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← h_disjoint_sup]
    exact hf_in_eigenspace
  exact hf_ne hf_zero

/-!
## Spectral proof of `Edeg 1 = degreeSubspace 1`

The dimension of `Edeg 1` from `johnson_adjacency_eigenspace_dim` matches that of
`degreeSubspace 1`, which with the inclusion `degreeSubspace 1 ≤ Edeg 1` gives equality.
-/

/-- For `0 < k < m` with `1 ≤ min k (m - k)`, `Edeg m k 1 = degreeSubspace m k 1`.

`degreeSubspace 1 ≤ Edeg 1` (`Slice.Fourier.degreeSubspace_le_Edeg`), and both have dimension
`m - 1`: `Slice.Fourier.finrank_degreeSubspace_one` and `finrank_Edeg_from_spectrum` with
`mult_J m 1 = m - 1`. -/
lemma Edeg_one_eq_degreeSubspace_spectral (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (h1 : 1 ≤ min k (m - k)) :
    Edeg m k 1 = degreeSubspace m k 1 := by
  -- `degreeSubspace 1 ≤ Edeg 1`, and both have dimension `m - 1`
  have h_le : degreeSubspace m k 1 ≤ Edeg m k 1 :=
    degreeSubspace_le_Edeg m k 1 hk hkm (by omega : 1 ≤ 1)
  have h_dim_deg : Module.finrank ℝ (degreeSubspace m k 1) = m - 1 :=
    finrank_degreeSubspace_one m k hk hkm h1
  have h_d_le : 1 ≤ JD m k := by
    unfold JD; simp only [Nat.min_def]; split_ifs <;> omega
  have h_dim_Edeg : Module.finrank ℝ (Edeg m k 1) = mult_J m 1 :=
    finrank_Edeg_from_spectrum m k 1 hk hkm h_d_le
  rw [mult_J_one] at h_dim_Edeg
  have h_dim_eq : Module.finrank ℝ (degreeSubspace m k 1) = Module.finrank ℝ (Edeg m k 1) := by
    rw [h_dim_deg, h_dim_Edeg]
  symm
  exact Submodule.eq_of_le_of_finrank_eq h_le h_dim_eq

/-- `Edeg m k 1 ≤ polyFilt m k 1`, since `Edeg 1 = degreeSubspace 1 ≤ polyFilt 1`
(`Edeg_one_eq_degreeSubspace_spectral`). -/
lemma Edeg_one_le_polyFilt_one_spectral (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (h1 : 1 ≤ min k (m - k)) :
    Edeg m k 1 ≤ polyFilt m k 1 := by
  rw [Edeg_one_eq_degreeSubspace_spectral m k hk hkm h1]
  exact degreeSubspace_le_polyFilt m k 1

/-- For `0 < k < m` with `1 ≤ min k (m - k)`, a function in `Edeg m k 1` that is orthogonal to
every element of `degreeSubspace m k 1` is zero: by `Edeg_one_eq_degreeSubspace_spectral` it is
orthogonal to itself. -/
lemma lambda1_eigenfunction_ortho_degreeSubspace_is_zero_spectral
    (m k : ℕ) (hk : 0 < k) (hkm : k < m) (h1 : 1 ≤ min k (m - k))
    (f : Slice m k → ℝ)
    (hf_eig : f ∈ Edeg m k 1)
    (hf_ortho : ∀ g ∈ degreeSubspace m k 1, l2Inner f g = 0) :
    f = 0 := by
  -- f ∈ Edeg 1 = degreeSubspace 1
  rw [Edeg_one_eq_degreeSubspace_spectral m k hk hkm h1] at hf_eig
  -- so `⟨f, f⟩ = 0`, as `f` is orthogonal to `degreeSubspace 1`
  have hf_self_ortho : l2Inner f f = 0 := hf_ortho f hf_eig
  -- ⟨f, f⟩ = avg(f²) = 0 implies f = 0
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
  unfold l2Inner Probability.avg at hf_self_ortho
  have h_card_pos : (0 : ℝ) < (Fintype.card (Slice m k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Slice m k))
  have h_sum_zero : ∑ S : Slice m k, f S * f S = 0 := by
    have := div_eq_zero_iff.mp hf_self_ortho
    rcases this with h | h
    · exact h
    · exact absurd h (ne_of_gt h_card_pos)
  have h_sq_zero : ∀ S : Slice m k, f S * f S = 0 := by
    have h_nonneg : ∀ S : Slice m k, 0 ≤ f S * f S := fun S => mul_self_nonneg (f S)
    intro S
    have := Finset.sum_eq_zero_iff_of_nonneg (fun S _ => h_nonneg S) |>.mp h_sum_zero
    exact this S (Finset.mem_univ S)
  ext S
  have := h_sq_zero S
  exact mul_self_eq_zero.mp this

/-- General dimension formula for `Edeg`: `dim(Edeg m k d) = C(m,d) - C(m,d-1)` for `d ≥ 1`,
and `= 1` for `d = 0`, when `d ≤ min k (m - k)`. It follows from `finrank_Edeg_from_spectrum`. -/
lemma finrank_Edeg_general_spectral (m k d : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : d ≤ min k (m - k)) :
    Module.finrank ℝ (Edeg m k d) = match d with
      | 0 => 1
      | n + 1 => Nat.choose m (n + 1) - Nat.choose m n := by
  have h_JD : d ≤ JD m k := by
    unfold JD
    have : min k (m - k) = Nat.min k (m - k) := rfl
    rw [this] at hd
    exact hd
  have h_dim := finrank_Edeg_from_spectrum m k d hk hkm h_JD
  rcases d with _ | d'
  · -- d = 0
    simp only
    rw [h_dim, mult_J_zero]
  · -- d = d' + 1
    simp only
    rw [h_dim]
    unfold mult_J
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- `dim(Edeg m k (d+1)) = C(m,d+1) - C(m,d)` for `d + 1 ≤ min k (m - k)`. -/
lemma finrank_Edeg_succ_spectral (m k d : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : d + 1 ≤ min k (m - k)) :
    Module.finrank ℝ (Edeg m k (d + 1)) = Nat.choose m (d + 1) - Nat.choose m d := by
  have h := finrank_Edeg_general_spectral m k (d + 1) hk hkm hd
  simp only at h
  exact h

/-- For `0 < k < m` and `d ≤ min k (m - k)`, `Edeg m k d ≠ ⊥`: by
`finrank_Edeg_general_spectral` its dimension is `1` for `d = 0` and `C(m, d) - C(m, d - 1) > 0`
otherwise, since `d - 1 < m / 2`. -/
lemma Edeg_nontrivial_spectral (m k d : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : d ≤ min k (m - k)) :
    Edeg m k d ≠ ⊥ := by
  intro h_eq_bot
  have h_fr_zero : Module.finrank ℝ (Edeg m k d) = 0 := by
    rw [h_eq_bot]
    exact finrank_bot ℝ _
  have h_fr := finrank_Edeg_general_spectral m k d hk hkm hd
  match d with
  | 0 =>
    simp only at h_fr
    omega
  | d' + 1 =>
    -- `dim Edeg (d' + 1) = C(m, d' + 1) - C(m, d') > 0`, since `d' + 1 ≤ min k (m - k) ≤ m/2`
    simp only at h_fr
    have h_pos : Nat.choose m (d' + 1) - Nat.choose m d' > 0 := by
      have h_lt_half : d' < m / 2 := by
        have h1 : d' + 1 ≤ min k (m - k) := hd
        have h2 : min k (m - k) ≤ m / 2 := by
          rcases le_or_gt k (m - k) with hcase | hcase
          · simp only [min_eq_left hcase]; omega
          · simp only [min_eq_right (le_of_lt hcase)]; omega
        omega
      have h_le : Nat.choose m d' ≤ Nat.choose m (d' + 1) :=
        Nat.choose_le_succ_of_lt_half_left h_lt_half
      -- Strict: equality would give `d' + 1 = m - d'` (`Nat.choose_succ_right_eq`), i.e.
      -- `m = 2d' + 1`, contradicting `d' < m/2`
      have h_ne : Nat.choose m d' ≠ Nat.choose m (d' + 1) := by
        intro h_eq
        have h_rel : Nat.choose m (d' + 1) * (d' + 1) = Nat.choose m d' * (m - d') := by
          exact Nat.choose_succ_right_eq m d'
        rw [h_eq] at h_rel
        have h_pos_choose : 0 < Nat.choose m (d' + 1) := by
          apply Nat.choose_pos; omega
        have h_eq_indices : d' + 1 = m - d' := Nat.eq_of_mul_eq_mul_left h_pos_choose h_rel
        omega
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne h_le h_ne)
    omega

/-! ### Orthogonal decompositions and invariant subspaces of the Markov operator -/

/-- For `k < m`, every function `f` on `Slice m k` and finite-dimensional subspace `V` admit a
decomposition `f = f_V + f_perp` with `f_V ∈ V` and `f_perp` orthogonal to `V` for `l2Inner`.

The proof takes the orthogonal projection onto the image of `V` in the inner product space
`SliceEuclidean m k`. -/
lemma exists_orthogonal_decomposition_wrt_subspace
    (m k : ℕ) (_hk : 0 < k) (hkm : k < m)
    (V : Submodule ℝ (Slice m k → ℝ)) [FiniteDimensional ℝ V]
    (f : Slice m k → ℝ) :
    ∃ (f_V f_perp : Slice m k → ℝ),
      f = f_V + f_perp ∧
      f_V ∈ V ∧
      (∀ g ∈ V, l2Inner f_perp g = 0) := by
  -- Orthogonal projection in the inner product space `SliceEuclidean m k`
  set equiv : (Slice m k → ℝ) ≃ₗ[ℝ] SliceEuclidean m k :=
    (WithLp.linearEquiv 2 ℝ (Slice m k → ℝ)).symm with hequiv

  set VE : Submodule ℝ (SliceEuclidean m k) :=
    V.map equiv.toLinearMap with hVE

  have h_fd : FiniteDimensional ℝ VE := inferInstance

  have h_proj : VE.HasOrthogonalProjection := inferInstance

  -- `VE ⊔ VEᗮ = ⊤`
  have h_sup : VE ⊔ VEᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection

  set fE : SliceEuclidean m k := equiv f with hfE
  have hfE_mem : fE ∈ (⊤ : Submodule ℝ (SliceEuclidean m k)) := Submodule.mem_top
  rw [← h_sup] at hfE_mem
  obtain ⟨fE_V, hfE_V_mem, fE_perp, hfE_perp_mem, hfE_eq⟩ := Submodule.mem_sup.mp hfE_mem

  -- transport the two components back to functions
  set f_V' := equiv.symm fE_V with hf_V'
  set f_perp' := equiv.symm fE_perp with hf_perp'

  refine ⟨f_V', f_perp', ?_, ?_, ?_⟩

  -- f = f_V + f_perp
  · calc f = equiv.symm (equiv f) := by simp
      _ = equiv.symm fE := by rw [hfE]
      _ = equiv.symm (fE_V + fE_perp) := by rw [hfE_eq]
      _ = equiv.symm fE_V + equiv.symm fE_perp := equiv.symm.map_add fE_V fE_perp
      _ = f_V' + f_perp' := by rw [hf_V', hf_perp']

  -- f_V ∈ V
  · have h_mem : fE_V ∈ VE := hfE_V_mem
    rw [Submodule.mem_map] at h_mem
    obtain ⟨g, hg_mem, hg_eq⟩ := h_mem
    have h_eq : f_V' = g := by
      rw [hf_V']
      have h_symm : equiv.symm fE_V = equiv.symm (equiv.toLinearMap g) := by
        congr 1
        exact hg_eq.symm
      rw [h_symm]
      simp
    rw [h_eq]
    exact hg_mem

  -- f_perp ⊥ V with respect to l2Inner
  · intro g hg
    have hE_mem : equiv.toLinearMap g ∈ VE := Submodule.mem_map_of_mem hg
    have h_ortho : @inner ℝ _ _ fE_perp (equiv g) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hE_mem hfE_perp_mem
    rw [inner_eq_stdInner_euclidean] at h_ortho
    have h_eq1 : fromSliceEuclidean fE_perp = f_perp' := by
      simp only [fromSliceEuclidean, hf_perp']
      rfl
    have h_eq2 : fromSliceEuclidean (equiv g) = g := by
      simp only [fromSliceEuclidean, hequiv]
      simp
    rw [h_eq1, h_eq2] at h_ortho
    rw [stdInner_eq_card_mul_l2Inner (le_of_lt hkm)] at h_ortho
    have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := by
      rw [Fintype.card_finset_len, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (le_of_lt hkm)).ne'
    exact (mul_eq_zero.mp h_ortho).resolve_left h_card_ne

/-- Let `V` be a subspace invariant under the Markov operator `P`, and assume `P` is
self-adjoint for `l2Inner`. If `P f = ev • f` and `f = f_V + f_perp` with `f_V ∈ V` and `f_perp ⊥ V`, then
`P f_perp = ev • f_perp`.

The difference `P f_perp - ev f_perp` equals `ev f_V - P f_V ∈ V` and is orthogonal to `V`
(`selfAdjoint_preserves_orthogonal_complement`), hence zero. -/
lemma eigenfunction_perp_component_is_eigenfunction
    (m k : ℕ) (_hk : 0 < k) (hkm : k < m)
    (V : Submodule ℝ (Slice m k → ℝ))
    (f f_V f_perp : Slice m k → ℝ) (ev : ℝ)
    (hf_decomp : f = f_V + f_perp)
    (hf_V : f_V ∈ V)
    (hf_perp : ∀ g ∈ V, l2Inner f_perp g = 0)
    (h_inv : ∀ g ∈ V, markovOpLinear g ∈ V)
    (h_sa : ∀ g h : Slice m k → ℝ, l2Inner g (markovOp h) = l2Inner (markovOp g) h)
    (hf_eig : markovOpLinear f = ev • f) :
    markovOpLinear f_perp = ev • f_perp := by
  -- `markovOp` preserves the orthogonal complement of `V`
  have hP_perp_ortho : ∀ h ∈ V, l2Inner (markovOp f_perp) h = 0 :=
    selfAdjoint_preserves_orthogonal_complement m k V h_inv h_sa f_perp hf_perp

  have hPf_eq : markovOpLinear (f_V + f_perp) = ev • (f_V + f_perp) := by
    rw [← hf_decomp]; exact hf_eig

  have hf_V_eig_or_inv : markovOpLinear f_V ∈ V := h_inv f_V hf_V

  have h_lin : markovOpLinear (f_V + f_perp) = markovOpLinear f_V + markovOpLinear f_perp :=
    markovOpLinear.map_add f_V f_perp
  have h_smul : ev • (f_V + f_perp) = ev • f_V + ev • f_perp := by
    ext S; simp [Pi.add_apply, Pi.smul_apply]; ring
  rw [h_lin, h_smul] at hPf_eq

  -- `diff = P f_perp - ev f_perp = ev f_V - P f_V` lies in `V` and is orthogonal to `V`
  let diff := fun S => markovOpLinear f_perp S - (ev • f_perp) S

  have h_diff_eq : diff = fun S => (ev • f_V) S - markovOpLinear f_V S := by
    ext S
    have h_eq_S := congrFun hPf_eq S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h_eq_S
    simp only [diff, Pi.smul_apply, smul_eq_mul]
    linarith

  have h_diff_in_V : (fun S => (ev • f_V) S - markovOpLinear f_V S) ∈ V := by
    have h1 : ev • f_V ∈ V := Submodule.smul_mem _ _ hf_V
    have h2 : markovOpLinear f_V ∈ V := hf_V_eig_or_inv
    have h_sub : (fun S => (ev • f_V) S - markovOpLinear f_V S) = ev • f_V - markovOpLinear f_V := rfl
    rw [h_sub]
    exact Submodule.sub_mem _ h1 h2

  have h_diff_ortho : ∀ h ∈ V, l2Inner diff h = 0 := by
    intro h hh
    have h1 : l2Inner (markovOp f_perp) h = 0 := hP_perp_ortho h hh
    have h2 : l2Inner (ev • f_perp) h = 0 := by
      show l2Inner (fun S => ev * f_perp S) h = 0
      rw [l2Inner_smul_left]
      exact mul_eq_zero_of_right _ (hf_perp h hh)
    calc l2Inner diff h
        = l2Inner (fun S => markovOpLinear f_perp S - (ev • f_perp) S) h := rfl
      _ = l2Inner (markovOp f_perp) h - l2Inner (ev • f_perp) h := by
          unfold l2Inner Probability.avg
          simp only [Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
          ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring

  have h_diff_self_zero : l2Inner diff diff = 0 := by
    have h_diff_mem : diff ∈ V := by rw [h_diff_eq]; exact h_diff_in_V
    exact h_diff_ortho diff h_diff_mem

  -- so `diff = 0` by positive definiteness of `l2Inner`
  have h_diff_zero : diff = 0 := by
    unfold l2Inner Probability.avg at h_diff_self_zero
    have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := by
      rw [Fintype.card_finset_len, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (le_of_lt hkm)).ne'
    have h_sum_zero : ∑ S : Slice m k, diff S * diff S = 0 := by
      have h1 : (∑ S : Slice m k, diff S * diff S) / (Fintype.card (Slice m k) : ℝ) = 0 :=
        h_diff_self_zero
      rw [div_eq_zero_iff] at h1
      cases h1 with
      | inl h => exact h
      | inr h => exact absurd h h_card_ne
    ext S
    have h_sq_sum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => mul_self_nonneg (diff i))
    rw [h_sq_sum] at h_sum_zero
    have h_sq := h_sum_zero S (Finset.mem_univ S)
    simp only [mul_self_eq_zero] at h_sq
    exact h_sq

  ext S
  have h_eq := congrFun h_diff_zero S
  simp only [diff, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h_eq ⊢
  linarith

/-- If `f₀` is the constant `c`, `f₁` has mean zero, and `(1 - ev) • f₀ = (ev - λ₁) • f₁`, then
`(1 - ev) c = 0` (take means of both sides). -/
lemma eigenvalue_decomposition_constant_zero
    (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (c ev : ℝ) (f₀ f₁ : Slice m k → ℝ)
    (hf₀_const : f₀ = fun _ => c)
    (hf₁_mean : mean f₁ = 0)
    (h_rearrange : (1 - ev) • f₀ = (ev - lambdaDeg m k 1) • f₁) :
    (1 - ev) * c = 0 := by
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
  -- Take means of both sides: (1 - ev) * c = (ev - λ₁) * 0 = 0
  have h_mean := congr_arg mean h_rearrange
  simp only [mean, Probability.avg, Pi.smul_apply, smul_eq_mul] at h_mean
  rw [hf₀_const] at h_mean
  simp only [Finset.sum_const, nsmul_eq_mul] at h_mean
  have h_sum_factor : ∑ x : Slice m k, (ev - lambdaDeg m k 1) * f₁ x =
      (ev - lambdaDeg m k 1) * ∑ x : Slice m k, f₁ x := (Finset.mul_sum _ _ _).symm
  rw [h_sum_factor] at h_mean
  have h_sum_zero : ∑ x : Slice m k, f₁ x = 0 := by
    have h_card_pos : (0 : ℝ) < (Fintype.card (Slice m k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Slice m k))
    have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := ne_of_gt h_card_pos
    have : mean f₁ = (∑ x : Slice m k, f₁ x) / Fintype.card (Slice m k) := rfl
    rw [hf₁_mean] at this
    have := div_eq_zero_iff.mp this.symm
    rcases this with h | h
    · exact h
    · exact absurd h h_card_ne
  rw [h_sum_zero, mul_zero, zero_div] at h_mean
  have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    exact Fintype.card_ne_zero
  field_simp at h_mean
  simp only [mul_zero] at h_mean
  have : Finset.univ.card = Fintype.card (Slice m k) := rfl
  rw [this] at h_mean
  rcases mul_eq_zero.mp h_mean with h_left | hc
  · -- case `card · (1 - ev) = 0` with `card ≠ 0`
    rcases mul_eq_zero.mp h_left with hcard | h1ev
    · exact absurd hcard h_card_ne
    · -- case `1 - ev = 0`
      simp only [h1ev, zero_mul]
  · -- case `c = 0`
    simp only [hc, mul_zero]

/-- The Markov operator acts as the scalar `λ₁` on `degreeSubspace 1`.

Representation-theoretically, this is Schur's lemma: since `P` commutes with the
`S_m`-action, it acts as a scalar `λ_d` on each irreducible subrepresentation
`S^{(m-d,d)}`, and `degreeSubspace 1` is the unique copy of the standard representation
`S^{(m-1,1)}`. The proof here uses `degreeSubspace_le_Edeg`. -/
theorem markovOp_acts_as_scalar_on_degreeSubspace_one (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (_h1 : 1 ≤ min k (m - k)) :
  ∀ f ∈ degreeSubspace m k 1, ∀ S : Slice m k,
    markovOp f S = lambdaDeg m k 1 * f S := by
  intro f hf S
  have hf_in_Edeg : f ∈ Edeg m k 1 :=
    degreeSubspace_le_Edeg m k 1 hk hkm (by omega : 1 ≤ 1) hf
  rw [Edeg, Module.End.mem_eigenspace_iff] at hf_in_Edeg
  have h_eq : markovOpLinear f S = lambdaDeg m k 1 • f S := by
    have := congr_fun hf_in_Edeg S
    exact this
  simp only [smul_eq_mul, markovOpLinear_apply] at h_eq
  exact h_eq
end Slice

