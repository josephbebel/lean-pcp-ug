import UniqueGames.RichGames.Section4.Balance
import UniqueGames.RichGames.Section4.RestrictInfluence

set_option maxHeartbeats 1000000

/-!
# `TR19-141` Appendix A.3 and §4.2 — the conditional pull-back law

Reference: Braverman–Khot–Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141, Lemma A.3 and
Lemmas 4.7, 4.8.

## What is here

* **Lemma A.3**, the two-sided multinomial-ratio estimate, in a *division-free*
  form: cross-multiplying
  `c(r,t) · binom(N; v) ≤ binom(N-u; v-u) ≤ C(r,t) · binom(N; v)`
  turns it into two inequalities between products of factorials, which is both easier to prove
  and easier to use.  The paper's constants `(20r)^{rt}` and `2^{rt}` become `(2κ)^u` and `2^u`,
  where `κ` is the constant in the hypothesis `N ≤ κ · v_i` (the paper takes `κ = 10r`).

  *Correction to the paper.*  `TR19-141`'s Lemma A.3 names `c(r,t) = 2^{-rt}` as the **lower**
  constant and `C(r,t) = (20r)^{rt}` as the **upper** one, but its own proof establishes the
  opposite pairing: the displayed ratio `binom(N;v)/binom(N-u;v-u)` is bounded *above* by
  `(20r)^u` (giving the lower bound on `binom(N-u;v-u)`) and *below* by `2^{-u}` (giving the
  upper bound).  The two constants are swapped in the statement.  Recorded in `ERRATA.md`.

* **Lemma 4.7**: `pullbackDistSpec_le_pullbackDist`, with the constant bound outside
  `n` (so uniform in `n`).  The proof is *not* the paper's:

  - The paper reduces `S_{2n,n} | π(A)=B` to `S_{2n-2d,n-d}` and then reads off display (2) from
    Lemma A.5 one size down.  That needs the index surgery
    `Fin (2n) \ A ≃ Fin (2(n-d))`, `Fin n \ B ≃ Fin (n-d)` **and** an induced bijection of
    `specMaps S` with `TwoToOne (Fin (2(n-d))) (Fin (n-d))`.
  - What is done here instead is to run the **same double count as display (1), inside the
    conditioning**.  The pairs `(π, x)` with `π(A) = B` whose pull-back has prescribed values on
    `A` and prescribed multiplicities off `A` are counted twice: by `π`
    (`condPairCount_eq_mul`, using that `π` restricted to `Aᶜ` is 2-to-1 onto `Bᶜ`) and by the
    pull-back (`condPairCount_eq_card_mul`, using that `μ_cond` is constant on the conditional
    colour class).  No bijection of 2-to-1 maps is ever built; only bijections of *points*, and
    the multinomial count is transported once to an arbitrary finite index type
    (`card_prescribed_mul_prod_factorial`).  The result is `specCount_mul_factorial`, which is
    display (2) cross-multiplied.
  - Lemma A.3 then finishes: `factorial_mul_prod_factorial_le` on the numerators (total `n`,
    parts `b_s`) and `factorial_mul_prod_factorial_ge` on the denominators (total `2n`, parts
    `2b_s`, `κ = 20m`), giving the constant `2^d (40m)^{2d}` — see `factorial_ineq_of_typical`.

  Lemma A.3 needs `n` large; the paper's Lemma 4.7 does not say so.  Here
  `pullbackDistSpec_le_of_typical` carries the explicit hypothesis `40 m d ≤ n`, and the uniform
  statement absorbs the finitely many smaller `n` into the constant via the crude bound
  `μ_cond ≤ |S_{2n,n}| · ν` (`pullbackDistSpec_le_card_mul`).  See `ERRATA.md` E19.

* **Typical points** in the paper's sense, for a general alphabet: every symbol occurs at least
  `2n/(20m)` times (the hypothesis `htyp` of the Lemma 4.7 statements).

* **Lemma 4.8**, comparing influence second moments under nested pairing
  conditions. Its atypicality error tends to zero with `n`; the counting
  proof uses a polynomial Chebyshev bound rather than the paper's exponential tail.

## Why there are no "pairs" in this file

The paper's Lemma 4.7 is about a *pair* `(z₁, z₂) ∈ ([m]^{2n})²` drawn by pulling back a pair
`(x₁, x₂)`.  But `(π⁻¹x₁, π⁻¹x₂) = π⁻¹(x₁, x₂)` where the pair is read as a single point over the
alphabet `[m] × [m]`.  So the pair distribution `μ` of Lemma 4.7 **is** the pull-back distribution
`ν_{2n,q}` at alphabet size `q = m²`, and `μ_cond` is its conditioning.  Everything below is
therefore stated for a single point over a general alphabet; the `m²` instantiation is a
relabelling of the alphabet, done at the point of use.
-/

namespace UniqueGames.RichGames
open Slice.SymmetricGroup

open Finset
open scoped Nat
open scoped BigOperators

noncomputable section

/-! ## `TR19-141` Lemma A.3 -/

/-- Every factor of `a·(a-1)···(a-k+1)` is at least `a - k`. -/
theorem pow_sub_le_descFactorial (a k : ℕ) : (a - k) ^ k ≤ a.descFactorial k :=
  le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ a) k) k)
    (Nat.pow_sub_le_descFactorial a k)

/-- **Lemma A.3, upper half (descending-factorial form).**  `∏ desc(A i, U i) ≤ 2^u desc(N, u)`
whenever every `A i` is at most `N` and `2u ≤ N`.  This is the estimate behind
`binom(N-u; A-U) ≤ 2^u binom(N; A)`. -/
theorem prod_descFactorial_le {ι : Type*} [Fintype ι] (N u : ℕ) (A U : ι → ℕ)
    (hA : ∀ i, A i ≤ N) (hu : ∑ i, U i = u) (hN : 2 * u ≤ N) :
    ∏ i, (A i).descFactorial (U i) ≤ 2 ^ u * N.descFactorial u := by
  classical
  have h1 : (∏ i, (A i).descFactorial (U i)) ≤ ∏ i : ι, N ^ (U i) := by
    refine Finset.prod_le_prod fun i _ => ?_
    exact (Nat.descFactorial_le_pow (A i) (U i)).trans (Nat.pow_le_pow_left (hA i) _)
  have h2 : (∏ i : ι, N ^ (U i)) = N ^ u := by
    rw [Finset.prod_pow_eq_pow_sum, hu]
  have h3 : N ^ u ≤ 2 ^ u * N.descFactorial u := by
    have hstep : N ^ u ≤ (2 * (N - u)) ^ u := by
      refine Nat.pow_le_pow_left ?_ u
      omega
    refine hstep.trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (pow_sub_le_descFactorial N u)
  exact h1.trans (h2 ▸ h3)

/-- **Lemma A.3, lower half (descending-factorial form).**  `desc(N, u) ≤ (2κ)^u ∏ desc(A i, U i)`
whenever `N ≤ κ · A i` for every `i` and `2κu ≤ N`.  This is the estimate behind
`binom(N-u; A-U) ≥ (2κ)^{-u} binom(N; A)`.

The paper's hypothesis is `v_i ≥ n/(10r)`, i.e. `κ = 10r`; keeping `κ` a parameter is what lets
the same lemma serve both applications inside Lemma 4.7 (the numerator has total `n` and parts
`v_s/2`, the denominator total `2n` and parts `v_s`). -/
theorem descFactorial_le_prod {ι : Type*} [Fintype ι] (N u κ : ℕ) (A U : ι → ℕ)
    (hAN : ∀ i, N ≤ κ * A i) (hu : ∑ i, U i = u)
    (hN : 2 * κ * u ≤ N) :
    N.descFactorial u ≤ (2 * κ) ^ u * ∏ i, (A i).descFactorial (U i) := by
  classical
  -- each part, after removing `U i`, is still at least `N/(2κ)`
  have hUu : ∀ i, U i ≤ u := by
    intro i
    rw [← hu]
    exact Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hkey : ∀ i, N ≤ 2 * κ * (A i - U i) := by
    intro i
    have h1 : N ≤ κ * A i := hAN i
    have h2 : 2 * κ * U i ≤ N := le_trans (Nat.mul_le_mul_left _ (hUu i)) hN
    have h6 : 2 * N ≤ 2 * κ * A i := by
      have h7 := Nat.mul_le_mul_left 2 h1
      rwa [← mul_assoc] at h7
    have h4 : N + 2 * κ * U i ≤ 2 * κ * A i := by omega
    calc N ≤ 2 * κ * A i - 2 * κ * U i := Nat.le_sub_of_add_le h4
      _ = 2 * κ * (A i - U i) := (Nat.mul_sub _ _ _).symm
  have h1 : N.descFactorial u ≤ N ^ u := Nat.descFactorial_le_pow N u
  have h2 : N ^ u = ∏ i : ι, N ^ (U i) := by rw [Finset.prod_pow_eq_pow_sum, hu]
  have h3 : (∏ i : ι, N ^ (U i)) ≤ ∏ i : ι, (2 * κ) ^ (U i) * (A i - U i) ^ (U i) := by
    refine Finset.prod_le_prod fun i _ => ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (hkey i) _
  have h4 : (∏ i : ι, (2 * κ) ^ (U i) * (A i - U i) ^ (U i))
      = (2 * κ) ^ u * ∏ i : ι, (A i - U i) ^ (U i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu]
  have h5 : (∏ i : ι, (A i - U i) ^ (U i)) ≤ ∏ i : ι, (A i).descFactorial (U i) :=
    Finset.prod_le_prod fun i _ => pow_sub_le_descFactorial (A i) (U i)
  calc N.descFactorial u ≤ N ^ u := h1
    _ = ∏ i : ι, N ^ (U i) := h2
    _ ≤ ∏ i : ι, (2 * κ) ^ (U i) * (A i - U i) ^ (U i) := h3
    _ = (2 * κ) ^ u * ∏ i : ι, (A i - U i) ^ (U i) := h4
    _ ≤ (2 * κ) ^ u * ∏ i : ι, (A i).descFactorial (U i) := Nat.mul_le_mul_left _ h5

/-! ### Lemma A.3 in multinomial form, division-free

`binom(N; A) = N! / ∏ (A i)!`, so `binom(N-u; A-U) ≤ C · binom(N; A)` cross-multiplies to
`(N-u)! · ∏ (A i)! ≤ C · N! · ∏ (A i - U i)!`. -/

/-- **`TR19-141` Lemma A.3, upper half.**  `binom(N-u; A-U) ≤ 2^u · binom(N; A)`, cross-multiplied.

(The paper calls this constant `c(r,t) = 2^{-rt}` and puts it on the *other* side; see the module
docstring and `ERRATA.md`.) -/
theorem factorial_mul_prod_factorial_le {ι : Type*} [Fintype ι] (N u : ℕ) (A U : ι → ℕ)
    (hUA : ∀ i, U i ≤ A i) (hA : ∀ i, A i ≤ N) (hu : ∑ i, U i = u) (hN : 2 * u ≤ N) :
    (N - u)! * ∏ i, (A i)! ≤ 2 ^ u * ((N)! * ∏ i, (A i - U i)!) := by
  classical
  have huN : u ≤ N := by omega
  have hfacN : (N - u)! * N.descFactorial u = (N)! := Nat.factorial_mul_descFactorial huN
  have hfacA : ∀ i, (A i - U i)! * (A i).descFactorial (U i) = (A i)! :=
    fun i => Nat.factorial_mul_descFactorial (hUA i)
  have hprod : (∏ i, (A i)!)
      = (∏ i, (A i - U i)!) * ∏ i, (A i).descFactorial (U i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hfacA i).symm
  have hcore := prod_descFactorial_le N u A U hA hu hN
  calc (N - u)! * ∏ i, (A i)!
      = ((N - u)! * ∏ i, (A i - U i)!) * ∏ i, (A i).descFactorial (U i) := by
        rw [hprod]; ring
    _ ≤ ((N - u)! * ∏ i, (A i - U i)!) * (2 ^ u * N.descFactorial u) :=
        Nat.mul_le_mul_left _ hcore
    _ = 2 ^ u * (((N - u)! * N.descFactorial u) * ∏ i, (A i - U i)!) := by ring
    _ = 2 ^ u * ((N)! * ∏ i, (A i - U i)!) := by rw [hfacN]

/-- **`TR19-141` Lemma A.3, lower half.**  `binom(N; A) ≤ (2κ)^u · binom(N-u; A-U)`,
cross-multiplied. -/
theorem factorial_mul_prod_factorial_ge {ι : Type*} [Fintype ι] (N u κ : ℕ) (A U : ι → ℕ)
    (hκ : 1 ≤ κ) (hUA : ∀ i, U i ≤ A i) (hAN : ∀ i, N ≤ κ * A i) (hu : ∑ i, U i = u)
    (hN : 2 * κ * u ≤ N) :
    (N)! * ∏ i, (A i - U i)! ≤ (2 * κ) ^ u * ((N - u)! * ∏ i, (A i)!) := by
  classical
  have huN : u ≤ N := le_trans (Nat.le_mul_of_pos_left u (by omega)) hN
  have hfacN : (N - u)! * N.descFactorial u = (N)! := Nat.factorial_mul_descFactorial huN
  have hfacA : ∀ i, (A i - U i)! * (A i).descFactorial (U i) = (A i)! :=
    fun i => Nat.factorial_mul_descFactorial (hUA i)
  have hprod : (∏ i, (A i)!)
      = (∏ i, (A i - U i)!) * ∏ i, (A i).descFactorial (U i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hfacA i).symm
  have hcore := descFactorial_le_prod N u κ A U hAN hu hN
  calc (N)! * ∏ i, (A i - U i)!
      = ((N - u)! * ∏ i, (A i - U i)!) * N.descFactorial u := by rw [← hfacN]; ring
    _ ≤ ((N - u)! * ∏ i, (A i - U i)!) * ((2 * κ) ^ u * ∏ i, (A i).descFactorial (U i)) :=
        Nat.mul_le_mul_left _ hcore
    _ = (2 * κ) ^ u * ((N - u)! * ((∏ i, (A i - U i)!) * ∏ i, (A i).descFactorial (U i))) := by
        ring
    _ = (2 * κ) ^ u * ((N - u)! * ∏ i, (A i)!) := by rw [hprod]

/-! ## Multinomial counts on an arbitrary finite index set

`UniqueGames.RichGames.card_symbolClass_mul_prod_factorial` is the multinomial count for the
index type `Fin N`.  The conditional law of Lemma 4.7 needs the same count for the *complement
of a `Finset`* (the coordinates outside the conditioned block), so the count is transported here
to an arbitrary finite index type, and then to "functions on `ι` with prescribed values on `T`
and prescribed multiplicities off `T`".  This replaces the paper's index surgery `S_{2n,n}|π(A)=B ≅ S_{2n-2d,n-d}`: no bijection of
2-to-1 maps is built, only bijections of *points*. -/

/-- The multiplicity of the symbol `s` among the values of `z` on `T`. -/
def countOn {m : ℕ} [NeZero m] {ι : Type*} (T : Finset ι) (z : ι → ZMod m) (s : ZMod m) : ℕ :=
  (T.filter fun i => z i = s).card

theorem countOn_univ_eq_symbolCount {m N : ℕ} [NeZero m] (z : LongCodePoint m N) (s : ZMod m) :
    countOn univ z s = symbolCount z s := rfl

/-- Transporting a multiplicity along a bijection of the index type. -/
theorem countOn_univ_comp_equiv {m : ℕ} [NeZero m] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (z : ι → ZMod m) (s : ZMod m) :
    countOn univ (fun i' => z (e.symm i')) s = countOn univ z s := by
  classical
  refine Finset.card_bij' (fun i' _ => e.symm i') (fun i _ => e i) ?_ ?_ ?_ ?_
  · intro i' hi'
    rw [Finset.mem_filter] at hi' ⊢
    exact ⟨Finset.mem_univ _, hi'.2⟩
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa using hi.2
  · intro i' _; simp
  · intro i _; simp

/-- **The multinomial count on an arbitrary finite index type.** -/
theorem card_classOn_mul_prod_factorial {m : ℕ} [NeZero m] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (A : ZMod m → ℕ) (hA : ∑ s : ZMod m, A s = Fintype.card ι) :
    ((univ : Finset (ι → ZMod m)).filter fun z => ∀ s, countOn univ z s = A s).card
        * ∏ s : ZMod m, (A s)! = (Fintype.card ι)! := by
  classical
  set N := Fintype.card ι with hN
  set e : ι ≃ Fin N := Fintype.equivFin ι with he
  have hcard : ((univ : Finset (ι → ZMod m)).filter fun z => ∀ s, countOn univ z s = A s).card
      = (symbolClass m N A).card := by
    refine Finset.card_bij' (fun z _ => (fun i' => z (e.symm i') : LongCodePoint m N))
      (fun w _ => (fun i => w (e i))) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      rw [mem_symbolClass]
      intro s
      rw [← countOn_univ_eq_symbolCount, countOn_univ_comp_equiv e z s]
      exact hz.2 s
    · intro w hw
      rw [mem_symbolClass] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun s => ?_⟩
      have := countOn_univ_comp_equiv e.symm w s
      simp only [Equiv.symm_symm] at this
      rw [this, countOn_univ_eq_symbolCount]
      exact hw s
    · intro z _; funext i; simp
    · intro w _; funext i'; simp
  rw [hcard]
  exact card_symbolClass_mul_prod_factorial N A hA

/-- Counting on `Tᶜ` is counting on the subtype `{i // i ∈ Tᶜ}`. -/
theorem countOn_compl_eq {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (z : ι → ZMod m) (s : ZMod m) :
    countOn (univ : Finset {i : ι // i ∈ Tᶜ}) (fun i => z i.1) s = countOn Tᶜ z s := by
  classical
  refine Finset.card_bij' (fun i _ => i.1) (fun i hi => ⟨i, (Finset.mem_filter.1 hi).1⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨i.2, hi.2⟩
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i _; rfl
  · intro i _; rfl

/-- **The count of points with prescribed values on `T` and prescribed multiplicities off `T`.**
This is the one counting fact behind both halves of the conditional pull-back law: applied on
`[2n]` with `T` the conditioned block it counts the conditional colour class, and applied on `[n]`
with `T` the target block it counts the admissible `x`. -/
theorem card_prescribed_mul_prod_factorial {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T : Finset ι) (a : ι → ZMod m) (A : ZMod m → ℕ)
    (F : Finset (ι → ZMod m))
    (hF : ∀ w, w ∈ F ↔ ((∀ i ∈ T, w i = a i) ∧ ∀ s, countOn Tᶜ w s = A s))
    (hA : ∑ s : ZMod m, A s = Tᶜ.card) :
    F.card * ∏ s : ZMod m, (A s)! = (Tᶜ.card)! := by
  classical
  have hFeq : F = (univ : Finset (ι → ZMod m)).filter fun z =>
      (∀ i ∈ T, z i = a i) ∧ ∀ s, countOn Tᶜ z s = A s := by
    ext w
    rw [hF w, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  rw [hFeq]
  have hcardι : Fintype.card {i : ι // i ∈ Tᶜ} = Tᶜ.card := Fintype.card_coe _
  have hstep : ((univ : Finset (ι → ZMod m)).filter fun z =>
        (∀ i ∈ T, z i = a i) ∧ ∀ s, countOn Tᶜ z s = A s).card
      = ((univ : Finset ({i : ι // i ∈ Tᶜ} → ZMod m)).filter fun y =>
        ∀ s, countOn univ y s = A s).card := by
    refine Finset.card_bij' (fun z _ => (fun i : {i : ι // i ∈ Tᶜ} => z i.1))
      (fun y _ => (fun i => if h : i ∈ Tᶜ then y ⟨i, h⟩ else a i)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun s => by rw [countOn_compl_eq]; exact hz.2.2 s⟩
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, fun s => ?_⟩
      · intro i hi
        have hnot : i ∉ Tᶜ := by simpa using hi
        show (if h : i ∈ Tᶜ then y ⟨i, h⟩ else a i) = a i
        rw [dite_eq_right hnot]
      · rw [← countOn_compl_eq]
        have hres : (fun i : {i : ι // i ∈ Tᶜ} =>
            (fun i => if h : i ∈ Tᶜ then y ⟨i, h⟩ else a i) i.1) = y := by
          funext i
          show (if h : i.1 ∈ Tᶜ then y ⟨i.1, h⟩ else a i.1) = y i
          rw [dite_eq_left i.2]
        rw [hres]
        exact hy.2 s
    · intro z hz
      rw [Finset.mem_filter] at hz
      funext i
      show (if h : i ∈ Tᶜ then z (⟨i, h⟩ : {i : ι // i ∈ Tᶜ}).1 else a i) = z i
      by_cases h : i ∈ Tᶜ
      · rw [dite_eq_left h]
      · rw [dite_eq_right h]
        exact (hz.2.1 i (by simpa using h)).symm
    · intro y _
      funext i
      show (if h : i.1 ∈ Tᶜ then y ⟨i.1, h⟩ else a i.1) = y i
      rw [dite_eq_left i.2]
  rw [hstep, ← hcardι]
  exact card_classOn_mul_prod_factorial _ A (by rw [hcardι]; exact hA)

/-! ### Chebyshev on a prescribed source fibre

In the atypical part of Lemma 4.8, the first source point fixes a set `T` of coordinates and the
second source point is tested only on `T`.  This is the exact variance calculation needed there;
the full-alphabet estimate `card_symbolCount_far_le` is not enough for this conditional fibre. -/

set_option maxHeartbeats 1000000 in
theorem card_countOn_far_le {m n : ℕ} [NeZero m]
    (T : Finset (Fin n)) (s : ZMod m) {t : ℝ} (ht : 0 < t) :
    (((univ.filter fun x : LongCodePoint m n =>
        t < |(countOn T x s : ℝ) - (T.card : ℝ) / m|).card : ℝ)) * t ^ 2
      ≤ (m : ℝ) ^ n * (((T.card : ℝ) * ((m : ℝ) - 1)) / ((m : ℝ) * m)) := by
  classical
  by_cases hT : T.Nonempty
  · have hTcard : 0 < T.card := Finset.card_pos.mpr hT
    have hcount : ∀ x : LongCodePoint m n,
        countOn T x s = ∑ i ∈ T, if x i = s then 1 else 0 := by
      intro x
      rw [countOn, Finset.card_filter]
    have hswap : ∑ x : LongCodePoint m n, countOn T x s
        = ∑ i ∈ T, (univ.filter fun x : LongCodePoint m n => x i = s).card := by
      rw [Finset.sum_congr rfl fun x _ => hcount x, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => by rw [Finset.card_filter]
    have hswapR := congrArg (fun k : ℕ => (k : ℝ)) hswap
    push_cast at hswapR
    have hcoord : ∀ i : Fin n,
        ((univ.filter fun x : LongCodePoint m n => x i = s).card : ℝ) * (m : ℝ)
          = (m : ℝ) ^ n := by
      intro i
      have h := congrArg (fun k : ℕ => (k : ℝ))
        (card_filter_coord_mul (m := m) (N := n) i s)
      push_cast at h
      exact h
    have h1 : (∑ x : LongCodePoint m n, (countOn T x s : ℝ)) * (m : ℝ)
        = (T.card : ℝ) * (m : ℝ) ^ n := by
      rw [hswapR, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i hi => hcoord i]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsq : ∀ x : LongCodePoint m n, (countOn T x s) ^ 2
        = ∑ i ∈ T, ∑ j ∈ T,
            (if x i = s then 1 else 0) * (if x j = s then 1 else 0) := by
      intro x
      rw [hcount x, sq, Finset.sum_mul_sum]
    have hswap2 : ∑ x : LongCodePoint m n, (countOn T x s) ^ 2
        = ∑ i ∈ T, ∑ j ∈ T,
            (univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card := by
      rw [Finset.sum_congr rfl fun x _ => hsq x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxi : x i = s <;> by_cases hxj : x j = s <;> simp [hxi, hxj]
    have hinner : ∀ i ∈ T,
        (∑ j ∈ T, (univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card)
            * (m * m) = m * m ^ n + (T.erase i).card * m ^ n := by
      intro i hi
      have hsplit : ∑ j ∈ T, (univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card
          = (univ.filter fun x : LongCodePoint m n => x i = s ∧ x i = s).card
            + ∑ j ∈ T.erase i,
              (univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card := by
        rw [← Finset.add_sum_erase _ _ hi]
      have hset : (univ.filter fun x : LongCodePoint m n => x i = s ∧ x i = s)
            = univ.filter fun x : LongCodePoint m n => x i = s := by
        ext x
        simp
      have hdiag : (univ.filter fun x : LongCodePoint m n => x i = s ∧ x i = s).card
          * (m * m) = m * m ^ n := by
        rw [hset, ← mul_assoc, card_filter_coord_mul (m := m) (N := n) i s, mul_comm]
      rw [hsplit, add_mul, hdiag]
      have hoff : ∀ j ∈ T.erase i,
          (univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card * (m * m)
            = m ^ n := by
        intro j hj
        exact card_filter_coord_pair_mul
          (Ne.symm (Finset.ne_of_mem_erase hj)) s s
      rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul]
      exact_mod_cast rfl
    have hinnerR : ∀ i ∈ T,
        (∑ j ∈ T, ((univ.filter fun x : LongCodePoint m n => x i = s ∧ x j = s).card : ℝ))
            * ((m : ℝ) * m) = (m : ℝ) * (m : ℝ) ^ n
              + ((T.card : ℝ) - 1) * (m : ℝ) ^ n := by
      intro i hi
      have h := congrArg (fun k : ℕ => (k : ℝ)) (hinner i hi)
      push_cast at h
      have hcast : ((T.erase i).card : ℝ) = (T.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hi]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt hTcard))]
        norm_num
      rw [hcast] at h
      exact h
    have hswap2R := congrArg (fun k : ℕ => (k : ℝ)) hswap2
    push_cast at hswap2R
    have h2 : (∑ x : LongCodePoint m n, (countOn T x s : ℝ) ^ 2) * ((m : ℝ) * m)
        = (T.card : ℝ) * ((m : ℝ) * (m : ℝ) ^ n)
          + (T.card : ℝ) * ((T.card : ℝ) - 1) * (m : ℝ) ^ n := by
      rw [hswap2R, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i hi => hinnerR i hi]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have h1' : ∑ x : LongCodePoint m n, (countOn T x s : ℝ)
        = (T.card : ℝ) * (m : ℝ) ^ n / m := by
      field_simp
      linarith [h1]
    have h2' : ∑ x : LongCodePoint m n, (countOn T x s : ℝ) ^ 2
        = ((T.card : ℝ) * ((m : ℝ) * (m : ℝ) ^ n)
          + (T.card : ℝ) * ((T.card : ℝ) - 1) * (m : ℝ) ^ n) / ((m : ℝ) * m) := by
      field_simp
      linarith [h2]
    have hpt : ∀ x : LongCodePoint m n,
        ((countOn T x s : ℝ) - (T.card : ℝ) / m) ^ 2
          = (countOn T x s : ℝ) ^ 2
            - 2 * ((T.card : ℝ) / m) * (countOn T x s : ℝ)
            + ((T.card : ℝ) / m) ^ 2 := by
      intro x
      ring
    have hvar : ∑ x : LongCodePoint m n,
        ((countOn T x s : ℝ) - (T.card : ℝ) / m) ^ 2
      = (m : ℝ) ^ n * (((T.card : ℝ) * ((m : ℝ) - 1)) / ((m : ℝ) * m)) := by
      rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, card_longCodePoint, nsmul_eq_mul]
      push_cast
      rw [h1', h2']
      field_simp
      ring
    rw [← hvar]
    set S : Finset (LongCodePoint m n) :=
      univ.filter fun x => t < |(countOn T x s : ℝ) - (T.card : ℝ) / m| with hS
    have hsub : ∑ x ∈ S, t ^ 2
        ≤ ∑ x ∈ S, ((countOn T x s : ℝ) - (T.card : ℝ) / m) ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      have habs := sq_abs ((countOn T x s : ℝ) - (T.card : ℝ) / m)
      nlinarith [abs_nonneg ((countOn T x s : ℝ) - (T.card : ℝ) / m)]
    have hrest : ∑ x ∈ S, ((countOn T x s : ℝ) - (T.card : ℝ) / m) ^ 2
        ≤ ∑ x : LongCodePoint m n,
            ((countOn T x s : ℝ) - (T.card : ℝ) / m) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => sq_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul] at hsub
    exact hsub.trans hrest
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [hTempty]
    have hnot : ¬ t < 0 := by linarith
    have hfilter : (univ.filter fun x : LongCodePoint m n =>
        t < |(countOn (∅ : Finset (Fin n)) x s : ℝ) - ((∅ : Finset (Fin n)).card : ℝ) / m|) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      simpa [countOn] using (hnot (by simpa [countOn] using hx'))
    rw [hfilter]
    simp

/-! ## The conditioning `π(A) = B` -/

/-- A **`d`-fold pairing specification** — the paper's `π(A) = B` of §4.2 and Lemma 4.7.  It picks
`d` pairwise-disjoint *pairs* `{fst k, snd k}` of coordinates of `[2n]` and `d` distinct targets
`tgt k ∈ [n]`, and demands `π (fst k) = π (snd k) = tgt k`.

The paper takes `A = {2(n-(d-1))-1, …, 2n}`, `B = {n-(d-1), …, n}`, and says (Remark 4.5) that
this choice is "for notational convenience only". -/
structure PairingSpec (n d : ℕ) where
  /-- the first coordinate of the `k`-th pair -/
  fst : Fin d → Fin (2 * n)
  /-- the second coordinate of the `k`-th pair -/
  snd : Fin d → Fin (2 * n)
  /-- the common image of the `k`-th pair -/
  tgt : Fin d → Fin n
  /-- the first coordinates are distinct -/
  fst_inj : Function.Injective fst
  /-- the second coordinates are distinct -/
  snd_inj : Function.Injective snd
  /-- no coordinate is used twice -/
  fst_ne_snd : ∀ k l, fst k ≠ snd l
  /-- the targets are distinct -/
  tgt_inj : Function.Injective tgt

/-- The 2-to-1 maps realizing a pairing specification: the paper's event `π(A) = B`. -/
def specMaps {n d : ℕ} (S : PairingSpec n d) : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
  univ.filter fun π => ∀ k, π.1 (S.fst k) = S.tgt k ∧ π.1 (S.snd k) = S.tgt k

/-- **`μ_cond` of `TR19-141` Lemma 4.7**: the pull-back distribution with `π` conditioned on the
event `π(A) = B`. -/
def pullbackDistSpec (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : ℝ :=
  ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 = z).card : ℝ)
    / (((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ))

theorem pullbackDistSpec_nonneg (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : 0 ≤ pullbackDistSpec m S z := by
  unfold pullbackDistSpec
  positivity

/-! ### The two blocks `A ⊆ [2n]` and `B ⊆ [n]` -/

namespace PairingSpec

variable {n d : ℕ}

/-- The conditioned block `A ⊆ [2n]`: the `2d` coordinates used by the pairing. -/
def pairSet (S : PairingSpec n d) : Finset (Fin (2 * n)) :=
  (univ.image S.fst) ∪ (univ.image S.snd)

/-- The target block `B ⊆ [n]`. -/
def tgtSet (S : PairingSpec n d) : Finset (Fin n) := univ.image S.tgt

theorem mem_pairSet {S : PairingSpec n d} {i : Fin (2 * n)} :
    i ∈ S.pairSet ↔ (∃ k, S.fst k = i) ∨ ∃ k, S.snd k = i := by
  simp [pairSet]

theorem mem_tgtSet {S : PairingSpec n d} {j : Fin n} : j ∈ S.tgtSet ↔ ∃ k, S.tgt k = j := by
  simp [tgtSet]

theorem fst_mem_pairSet (S : PairingSpec n d) (k : Fin d) : S.fst k ∈ S.pairSet :=
  mem_pairSet.2 (Or.inl ⟨k, rfl⟩)

theorem snd_mem_pairSet (S : PairingSpec n d) (k : Fin d) : S.snd k ∈ S.pairSet :=
  mem_pairSet.2 (Or.inr ⟨k, rfl⟩)

theorem tgt_mem_tgtSet (S : PairingSpec n d) (k : Fin d) : S.tgt k ∈ S.tgtSet :=
  mem_tgtSet.2 ⟨k, rfl⟩

theorem card_tgtSet (S : PairingSpec n d) : S.tgtSet.card = d := by
  rw [tgtSet, Finset.card_image_of_injective _ S.tgt_inj, Finset.card_univ, Fintype.card_fin]

theorem card_pairSet (S : PairingSpec n d) : S.pairSet.card = 2 * d := by
  classical
  have hdisj : Disjoint (univ.image S.fst) (univ.image S.snd) := by
    rw [Finset.disjoint_left]
    rintro i hi hi'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨k, rfl⟩ := hi
    obtain ⟨l, hl⟩ := hi'
    exact S.fst_ne_snd k l hl.symm
  rw [pairSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ S.fst_inj, Finset.card_image_of_injective _ S.snd_inj]
  simp [two_mul]

/-- A pairing specification forces `d ≤ n`: the targets are `d` distinct elements of `[n]`. -/
theorem le_of_pairingSpec (S : PairingSpec n d) : d ≤ n := by
  have := Fintype.card_le_of_injective S.tgt S.tgt_inj
  simpa using this

theorem card_compl_tgtSet (S : PairingSpec n d) : S.tgtSetᶜ.card = n - d := by
  rw [Finset.card_compl, card_tgtSet, Fintype.card_fin]

theorem card_compl_pairSet (S : PairingSpec n d) : S.pairSetᶜ.card = 2 * (n - d) := by
  have hd := S.le_of_pairingSpec
  rw [Finset.card_compl, card_pairSet, Fintype.card_fin]
  omega

end PairingSpec

/-! ### `π(A) = B` exactly: the fibres over `Bᶜ` avoid `A` -/

theorem mem_specMaps_iff {n d : ℕ} {S : PairingSpec n d}
    {π : TwoToOne (Fin (2 * n)) (Fin n)} :
    π ∈ specMaps S ↔ ∀ k, π.1 (S.fst k) = S.tgt k ∧ π.1 (S.snd k) = S.tgt k := by
  simp [specMaps]

/-! ### Restricting a pairing specification to a sub-family of its pairs

`TR19-141`'s Lemma 4.8 lives on the space *already conditioned* on the influence pair — the
parenthetical "`π(2n-1) = π(2n) = n` is pre-defined" — and its `A` carries only the remaining
`d-1` pairs, whereas Lemma 4.7's `A`, four lines earlier, carries all `d` (`ERRATA.md` E20).
Both sides of Lemma 4.8 are therefore averages over the `specMaps` of two specifications, one
*refining* the other: the full `S` on the left and, on the right, the sub-specification carrying
only the pre-defined pair.

`reindex` is the general refinement (keep the pairs indexed by an injection `Fin e → Fin d`),
`single` the case Lemma 4.8 needs, and `cons` the converse operation — build a specification with
a *prescribed* `0`-th pair; this is how Lemma 4.9 supplies the influence pair, and how a
complete pair system in the sense of Definition 2.11 is turned into a `PairingSpec`. -/

namespace PairingSpec

variable {n d : ℕ}

/-- **Restrict a pairing specification to a sub-family of its pairs**: keep the pairs indexed by
an injection `σ : Fin e → Fin d` and discard the rest.  The conditioning `π(A) = B` it imposes is
*weaker* (`specMaps_subset_reindex`). -/
def reindex (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d) (hσ : Function.Injective σ) :
    PairingSpec n e where
  fst := S.fst ∘ σ
  snd := S.snd ∘ σ
  tgt := S.tgt ∘ σ
  fst_inj := S.fst_inj.comp hσ
  snd_inj := S.snd_inj.comp hσ
  fst_ne_snd k l := S.fst_ne_snd (σ k) (σ l)
  tgt_inj := S.tgt_inj.comp hσ

@[simp] theorem reindex_fst (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) (k : Fin e) : (S.reindex σ hσ).fst k = S.fst (σ k) := rfl

@[simp] theorem reindex_snd (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) (k : Fin e) : (S.reindex σ hσ).snd k = S.snd (σ k) := rfl

@[simp] theorem reindex_tgt (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) (k : Fin e) : (S.reindex σ hσ).tgt k = S.tgt (σ k) := rfl

theorem pairSet_reindex_subset (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) : (S.reindex σ hσ).pairSet ⊆ S.pairSet := by
  intro i hi
  rcases mem_pairSet.1 hi with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact mem_pairSet.2 (Or.inl ⟨σ k, hk⟩)
  · exact mem_pairSet.2 (Or.inr ⟨σ k, hk⟩)

theorem tgtSet_reindex_subset (S : PairingSpec n d) {e : ℕ} (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) : (S.reindex σ hσ).tgtSet ⊆ S.tgtSet := by
  intro j hj
  obtain ⟨k, hk⟩ := mem_tgtSet.1 hj
  exact mem_tgtSet.2 ⟨σ k, hk⟩

/-- The sub-specification carrying **only the `k`-th pair**: the "pre-defined pair" of
`TR19-141` Lemma 4.8. -/
def single (S : PairingSpec n d) (k : Fin d) : PairingSpec n 1 :=
  S.reindex (fun _ => k) fun a b _ => Subsingleton.elim a b

@[simp] theorem single_fst (S : PairingSpec n d) (k : Fin d) (l : Fin 1) :
    (S.single k).fst l = S.fst k := rfl

@[simp] theorem single_snd (S : PairingSpec n d) (k : Fin d) (l : Fin 1) :
    (S.single k).snd l = S.snd k := rfl

@[simp] theorem single_tgt (S : PairingSpec n d) (k : Fin d) (l : Fin 1) :
    (S.single k).tgt l = S.tgt k := rfl

/-- The sub-specification carrying the **first `e` pairs**. -/
def take (S : PairingSpec n d) {e : ℕ} (h : e ≤ d) : PairingSpec n e :=
  S.reindex (Fin.castLE h) (Fin.castLE_injective h)

@[simp] theorem take_fst (S : PairingSpec n d) {e : ℕ} (h : e ≤ d) (k : Fin e) :
    (S.take h).fst k = S.fst (Fin.castLE h k) := rfl

@[simp] theorem take_snd (S : PairingSpec n d) {e : ℕ} (h : e ≤ d) (k : Fin e) :
    (S.take h).snd k = S.snd (Fin.castLE h k) := rfl

@[simp] theorem take_tgt (S : PairingSpec n d) {e : ℕ} (h : e ≤ d) (k : Fin e) :
    (S.take h).tgt k = S.tgt (Fin.castLE h k) := rfl

/-- **Adjoin a pair** `{i, i'} ↦ j` to `S` as its new `0`-th pair — the inverse of `single`/`take`
at the head. -/
def cons (i i' : Fin (2 * n)) (j : Fin n) (S : PairingSpec n d) (hii' : i ≠ i')
    (hi : i ∉ S.pairSet) (hi' : i' ∉ S.pairSet) (hj : j ∉ S.tgtSet) : PairingSpec n (d + 1) where
  fst := Fin.cons i S.fst
  snd := Fin.cons i' S.snd
  tgt := Fin.cons j S.tgt
  fst_inj := Fin.cons_injective_of_injective
    (by rintro ⟨k, hk⟩; exact hi (by rw [← hk]; exact S.fst_mem_pairSet k)) S.fst_inj
  snd_inj := Fin.cons_injective_of_injective
    (by rintro ⟨k, hk⟩; exact hi' (by rw [← hk]; exact S.snd_mem_pairSet k)) S.snd_inj
  tgt_inj := Fin.cons_injective_of_injective
    (by rintro ⟨k, hk⟩; exact hj (by rw [← hk]; exact S.tgt_mem_tgtSet k)) S.tgt_inj
  fst_ne_snd k l := by
    induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => simpa using hii'
      | succ l =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact fun h => hi (by rw [h]; exact S.snd_mem_pairSet l)
    | succ k =>
      induction l using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact fun h => hi' (by rw [← h]; exact S.fst_mem_pairSet k)
      | succ l =>
        simp only [Fin.cons_succ]
        exact S.fst_ne_snd k l

@[simp] theorem cons_fst_zero (i i' : Fin (2 * n)) (j : Fin n) (S : PairingSpec n d)
    (hii' : i ≠ i') (hi : i ∉ S.pairSet) (hi' : i' ∉ S.pairSet) (hj : j ∉ S.tgtSet) :
    (cons i i' j S hii' hi hi' hj).fst 0 = i := rfl

@[simp] theorem cons_snd_zero (i i' : Fin (2 * n)) (j : Fin n) (S : PairingSpec n d)
    (hii' : i ≠ i') (hi : i ∉ S.pairSet) (hi' : i' ∉ S.pairSet) (hj : j ∉ S.tgtSet) :
    (cons i i' j S hii' hi hi' hj).snd 0 = i' := rfl

@[simp] theorem cons_tgt_zero (i i' : Fin (2 * n)) (j : Fin n) (S : PairingSpec n d)
    (hii' : i ≠ i') (hi : i ∉ S.pairSet) (hi' : i' ∉ S.pairSet) (hj : j ∉ S.tgtSet) :
    (cons i i' j S hii' hi hi' hj).tgt 0 = j := rfl

/-- **A complete pair condition (Definition 2.11) is a pairing specification.**  `IsPairSystem`
(`Slice.SymmetricGroup.IsPairSystem`) states the `2k` distinctness conditions as injectivity of a
single map on `Fin k × Bool`; unpacking it gives exactly the four fields. -/
def ofPairSystem {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} {T : Fin k → Fin n}
    (hS : IsPairSystem S₁ S₂) (hT : Function.Injective T) : PairingSpec n k where
  fst := S₁
  snd := S₂
  tgt := T
  fst_inj := by
    intro a b hab
    have : ((a, true) : Fin k × Bool) = (b, true) := hS (by simpa using hab)
    exact congrArg Prod.fst this
  snd_inj := by
    intro a b hab
    have : ((a, false) : Fin k × Bool) = (b, false) := hS (by simpa using hab)
    exact congrArg Prod.fst this
  fst_ne_snd a b := by
    intro hab
    have : ((a, true) : Fin k × Bool) = (b, false) := hS (by simpa using hab)
    exact Bool.noConfusion (congrArg Prod.snd this)
  tgt_inj := hT

@[simp] theorem ofPairSystem_fst {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} {T : Fin k → Fin n}
    (hS : IsPairSystem S₁ S₂) (hT : Function.Injective T) (a : Fin k) :
    (ofPairSystem hS hT).fst a = S₁ a := rfl

@[simp] theorem ofPairSystem_snd {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} {T : Fin k → Fin n}
    (hS : IsPairSystem S₁ S₂) (hT : Function.Injective T) (a : Fin k) :
    (ofPairSystem hS hT).snd a = S₂ a := rfl

@[simp] theorem ofPairSystem_tgt {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} {T : Fin k → Fin n}
    (hS : IsPairSystem S₁ S₂) (hT : Function.Injective T) (a : Fin k) :
    (ofPairSystem hS hT).tgt a = T a := rfl

end PairingSpec

/-- **Restricting a specification weakens the conditioning**: every `π` realizing `S` realizes
each of its sub-specifications. -/
theorem specMaps_subset_reindex {n d e : ℕ} (S : PairingSpec n d) (σ : Fin e → Fin d)
    (hσ : Function.Injective σ) : specMaps S ⊆ specMaps (S.reindex σ hσ) := by
  intro π hπ
  rw [mem_specMaps_iff] at hπ ⊢
  exact fun k => hπ (σ k)

theorem specMaps_subset_single {n d : ℕ} (S : PairingSpec n d) (k : Fin d) :
    specMaps S ⊆ specMaps (S.single k) :=
  specMaps_subset_reindex S _ _

theorem specMaps_subset_take {n d e : ℕ} (S : PairingSpec n d) (h : e ≤ d) :
    specMaps S ⊆ specMaps (S.take h) :=
  specMaps_subset_reindex S _ _

/-- The sub-specification carrying only the `k`-th pair conditions on exactly `π(i) = π(i') = j`.

In terms of `condMaps` (module `UniqueGames.RichGames.Section4.RestrictInfluence`, not imported
here) this says `specMaps (S.single k) = condMaps n (S.fst k) (S.snd k) (S.tgt k)`; that
identification is `UniqueGames.RichGames.specMaps_single_eq_condMaps`. -/
theorem specMaps_single {n d : ℕ} (S : PairingSpec n d) (k : Fin d) :
    specMaps (S.single k)
      = univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          π.1 (S.fst k) = S.tgt k ∧ π.1 (S.snd k) = S.tgt k := by
  ext π
  simp [mem_specMaps_iff]

/-- **A pairing specification is a complete pair condition in the sense of Definition 2.11**, and
its `specMaps`-average of `F²` is literally `twoToOneCondSq`, the conditional second moment with
which Definition 2.11 and `hypercontractivity_twoToOne` are stated.  This is what lets
`TR19-141` Lemma 4.8 compose with Lemma 4.9. -/
theorem twoToOneCondSq_eq {n d : ℕ} (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ)
    (S : PairingSpec n d) :
    twoToOneCondSq F S.fst S.snd S.tgt
      = (∑ π ∈ specMaps S, F π ^ 2) / ((specMaps S).card : ℝ) := rfl

/-- `specMaps` of a `cons` is `specMaps` of the tail cut down by the new pair. -/
theorem specMaps_cons {n d : ℕ} (i i' : Fin (2 * n)) (j : Fin n) (S : PairingSpec n d)
    (hii' : i ≠ i') (hi : i ∉ S.pairSet) (hi' : i' ∉ S.pairSet) (hj : j ∉ S.tgtSet) :
    specMaps (PairingSpec.cons i i' j S hii' hi hi' hj)
      = (specMaps S).filter fun π => π.1 i = j ∧ π.1 i' = j := by
  ext π
  rw [Finset.mem_filter, mem_specMaps_iff, mem_specMaps_iff]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · simpa [PairingSpec.cons] using h k.succ
    · simpa [PairingSpec.cons] using h 0
  · rintro ⟨hS, h0⟩ k
    induction k using Fin.cases with
    | zero => simpa [PairingSpec.cons] using h0
    | succ k => simpa [PairingSpec.cons] using hS k


/-- **The conditioning is exact**: for `π` with `π(A) = B`, a coordinate lands in `B` *iff* it
lies in `A`.  This is the reason the conditional law is a pull-back law "one size down": the
`2d` conditioned coordinates take up the whole of `B`, so what is left is a 2-to-1 map
`Aᶜ → Bᶜ`. -/
theorem mem_pairSet_iff_of_mem_specMaps {n d : ℕ} {S : PairingSpec n d}
    {π : TwoToOne (Fin (2 * n)) (Fin n)} (hπ : π ∈ specMaps S) (i : Fin (2 * n)) :
    π.1 i ∈ S.tgtSet ↔ i ∈ S.pairSet := by
  classical
  rw [mem_specMaps_iff] at hπ
  constructor
  · intro hi
    obtain ⟨k, hk⟩ := PairingSpec.mem_tgtSet.1 hi
    -- the fibre of `tgt k` has exactly two elements, and both `fst k` and `snd k` lie in it
    set F : Finset (Fin (2 * n)) := univ.filter fun i => π.1 i = S.tgt k with hF
    have hFcard : F.card = 2 := π.2 (S.tgt k)
    have hsub : ({S.fst k, S.snd k} : Finset (Fin (2 * n))) ⊆ F := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hF, Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_univ _, (hπ k).1⟩
      · exact ⟨Finset.mem_univ _, (hπ k).2⟩
    have hpair : ({S.fst k, S.snd k} : Finset (Fin (2 * n))).card = 2 :=
      Finset.card_pair (S.fst_ne_snd k k)
    have hEq : ({S.fst k, S.snd k} : Finset (Fin (2 * n))) = F :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hpair, hFcard])
    have hiF : i ∈ F := by rw [hF, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk.symm⟩
    rw [← hEq, Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl
    · exact S.fst_mem_pairSet k
    · exact S.snd_mem_pairSet k
  · intro hi
    rcases PairingSpec.mem_pairSet.1 hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(hπ k).1]; exact S.tgt_mem_tgtSet k
    · rw [(hπ k).2]; exact S.tgt_mem_tgtSet k

/-- The restriction of `π` to `Aᶜ` is 2-to-1 onto `Bᶜ`. -/
theorem card_fibre_compl_of_mem_specMaps {n d : ℕ} {S : PairingSpec n d}
    {π : TwoToOne (Fin (2 * n)) (Fin n)} (hπ : π ∈ specMaps S) {j : Fin n} (hj : j ∉ S.tgtSet) :
    (S.pairSetᶜ.filter fun i => π.1 i = j).card = 2 := by
  classical
  have hset : (S.pairSetᶜ.filter fun i => π.1 i = j) = univ.filter fun i => π.1 i = j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨fun hi => hj ?_, h⟩
      rw [← h]
      exact (mem_pairSet_iff_of_mem_specMaps hπ i).2 hi
  rw [hset]
  exact π.2 j

/-- **The multiplicity identity off the conditioned block.**  Each symbol occurs in `π⁻¹(x)`
restricted to `Aᶜ` exactly twice as often as it occurs in `x` restricted to `Bᶜ`. -/
theorem countOn_compl_pullback {m : ℕ} [NeZero m] {n d : ℕ} {S : PairingSpec n d}
    {π : TwoToOne (Fin (2 * n)) (Fin n)} (hπ : π ∈ specMaps S) (x : LongCodePoint m n)
    (s : ZMod m) :
    countOn S.pairSetᶜ (pullback π.1 x) s = 2 * countOn S.tgtSetᶜ x s := by
  classical
  have hmaps : ∀ i ∈ (S.pairSetᶜ.filter fun i => pullback π.1 x i = s),
      π.1 i ∈ (S.tgtSetᶜ.filter fun j => x j = s) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_compl] at hi
    rw [Finset.mem_filter, Finset.mem_compl]
    exact ⟨fun hc => hi.1 ((mem_pairSet_iff_of_mem_specMaps hπ i).1 hc), hi.2⟩
  rw [countOn, Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ j ∈ (S.tgtSetᶜ.filter fun j => x j = s),
      ((S.pairSetᶜ.filter fun i => pullback π.1 x i = s).filter fun i => π.1 i = j).card = 2 := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_compl] at hj
    have hset : ((S.pairSetᶜ.filter fun i => pullback π.1 x i = s).filter fun i => π.1 i = j)
        = S.pairSetᶜ.filter fun i => π.1 i = j := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        show x (π.1 i) = s
        rw [h2]; exact hj.2
    rw [hset]
    exact card_fibre_compl_of_mem_specMaps hπ hj.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, countOn]

/-! ### The conditional colour class and the double count

The paper's display (2) is obtained here **without** the index surgery
`S_{2n,n}|π(A)=B ≅ S_{2n-2d,n-d}`.  Instead the same double count that proves display (1) is run
*inside* the conditioning: the pairs `(π, x)` with `π(A) = B` whose pull-back has prescribed
values on `A` and prescribed multiplicities off `A` are counted (i) by `π` — for each of the
`|specMaps S|` maps the admissible `x` are the points of `[m]^n` with prescribed values on `B` and
prescribed multiplicities off `B` — and (ii) by the pull-back, which is equidistributed over the
conditional colour class. -/

/-- Every index carries exactly one symbol, so the multiplicities on `T` sum to `|T|`. -/
theorem sum_countOn {m : ℕ} [NeZero m] {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (z : ι → ZMod m) : ∑ s : ZMod m, countOn T z s = T.card := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := z) (s := T) (t := (univ : Finset (ZMod m)))
    (fun i _ => mem_univ _)
  simpa [countOn] using this.symm

/-- Splitting a multiplicity along a `Finset` and its complement. -/
theorem countOn_add_countOn_compl {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (z : ι → ZMod m) (s : ZMod m) :
    countOn T z s + countOn Tᶜ z s = countOn univ z s := by
  classical
  have hdisj : Disjoint (T.filter fun i => z i = s) (Tᶜ.filter fun i => z i = s) :=
    Finset.disjoint_filter_filter disjoint_compl_right
  rw [countOn, countOn, countOn, ← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    Finset.union_compl]

/-- Two points agreeing on `T` with the same multiplicities off `T` differ by a permutation
fixing `T` pointwise. -/
theorem exists_perm_of_countOn_univ_eq {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z w : ι → ZMod m} (h : ∀ s, countOn univ z s = countOn univ w s) :
    ∃ σ : Equiv.Perm ι, ∀ i, z (σ i) = w i := by
  classical
  have hcard : ∀ s : ZMod m,
      Fintype.card {i : ι // w i = s} = Fintype.card {i : ι // z i = s} := by
    intro s
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h s).symm
  exact ⟨Equiv.ofFiberEquiv fun s => Fintype.equivOfCardEq (hcard s),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem exists_perm_fixing_of_countOn_compl_eq {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T : Finset ι) {z w : ι → ZMod m} (hT : ∀ i ∈ T, w i = z i)
    (hc : ∀ s, countOn Tᶜ w s = countOn Tᶜ z s) :
    ∃ σ : Equiv.Perm ι, (∀ i ∈ T, σ i = i) ∧ ∀ i, z (σ i) = w i := by
  classical
  have hsub : ∀ s, countOn (univ : Finset {i : ι // i ∈ Tᶜ}) (fun i => z i.1) s
      = countOn (univ : Finset {i : ι // i ∈ Tᶜ}) (fun i => w i.1) s := by
    intro s
    rw [countOn_compl_eq, countOn_compl_eq, hc s]
  obtain ⟨τ, hτ⟩ := exists_perm_of_countOn_univ_eq hsub
  refine ⟨Equiv.Perm.subtypeCongr τ (Equiv.refl {i : ι // ¬ i ∈ Tᶜ}), ?_, ?_⟩
  · intro i hi
    have hnot : ¬ i ∈ Tᶜ := by simpa using hi
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ hnot]
    rfl
  · intro i
    by_cases hi : i ∈ Tᶜ
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
      exact hτ ⟨i, hi⟩
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
      have : i ∈ T := by simpa using hi
      exact (hT i this).symm

/-- The value that `x` is forced to take on the target block `B` when `π⁻¹(x) = z`. -/
def specVal {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d) (z : LongCodePoint m (2 * n))
    (j : Fin n) : ZMod m :=
  if h : ∃ k, S.tgt k = j then z (S.fst h.choose) else 0

theorem specVal_tgt {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) (k : Fin d) : specVal S z (S.tgt k) = z (S.fst k) := by
  have h : ∃ l, S.tgt l = S.tgt k := ⟨k, rfl⟩
  rw [specVal, dite_eq_left h, S.tgt_inj h.choose_spec]

/-- **The conditional colour class** of `z`: the points agreeing with `z` on `A` and carrying the
same multiplicities off `A`. -/
def condClass (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d) (z : LongCodePoint m (2 * n)) :
    Finset (LongCodePoint m (2 * n)) :=
  univ.filter fun w => (∀ i ∈ S.pairSet, w i = z i)
    ∧ ∀ s, countOn S.pairSetᶜ w s = countOn S.pairSetᶜ z s

theorem mem_condClass {m : ℕ} [NeZero m] {n d : ℕ} {S : PairingSpec n d}
    {z w : LongCodePoint m (2 * n)} :
    w ∈ condClass m S z ↔ (∀ i ∈ S.pairSet, w i = z i)
      ∧ ∀ s, countOn S.pairSetᶜ w s = countOn S.pairSetᶜ z s := by
  simp [condClass]

theorem self_mem_condClass {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : z ∈ condClass m S z :=
  mem_condClass.2 ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The numerator of `μ_cond`: the pairs `(π, x)` with `π(A) = B` and `π⁻¹(x) = z`. -/
def specCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d) (z : LongCodePoint m (2 * n)) :
    ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 = z).card

theorem pullbackDistSpec_eq_specCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) :
    pullbackDistSpec m S z = (specCount m S z : ℝ)
      / (((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) := rfl

/-- The numerator of the conditioned pull-back law is the exact `(π, x)` fibre sum.

This is the division-free normalization used in Lemma 4.8. -/
theorem sum_specCount_mul {m n : ℕ} [NeZero m] {d : ℕ} (S : PairingSpec n d)
    (F : LongCodePoint m (2 * n) → ℝ) :
    ∑ z : LongCodePoint m (2 * n), (specCount m S z : ℝ) * F z
      = ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n, F (pullback π.1 x) := by
  classical
  set P : Finset (TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n) :=
    univ.filter fun p => p.1 ∈ specMaps S with hP
  have hprod : (∑ p ∈ P, F (pullback p.1.1 p.2))
      = ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n, F (pullback π.1 x) := by
    rw [hP, Finset.sum_filter, Fintype.sum_prod_type, specMaps, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : π ∈ specMaps S
    · simp
    · simp
  have hfib : (∑ z : LongCodePoint m (2 * n),
        ∑ p ∈ P.filter fun p => pullback p.1.1 p.2 = z,
          F (pullback p.1.1 p.2))
      = ∑ p ∈ P, F (pullback p.1.1 p.2) :=
    Finset.sum_fiberwise_of_maps_to
      (fun p _ => Finset.mem_univ (pullback p.1.1 p.2)) _
  rw [← hprod, ← hfib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hset : P.filter (fun p => pullback p.1.1 p.2 = z)
      = univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          (p.1 ∈ specMaps S) ∧ pullback p.1.1 p.2 = z := by
    rw [hP, Finset.filter_filter]
  rw [Finset.sum_congr rfl fun p hp => (by
      rw [(Finset.mem_filter.1 hp).2] : F (pullback p.1.1 p.2) = F z),
    Finset.sum_const, hset, nsmul_eq_mul, specCount]

/-- **`μ_cond` is constant on the conditional colour class.** -/
theorem specCount_eq_of_mem_condClass (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z w : LongCodePoint m (2 * n)} (hw : w ∈ condClass m S z) :
    specCount m S w = specCount m S z := by
  classical
  obtain ⟨hval, hcnt⟩ := mem_condClass.1 hw
  obtain ⟨σ, hfix, hσ⟩ := exists_perm_fixing_of_countOn_compl_eq S.pairSet hval hcnt
  have hfix' : ∀ i ∈ S.pairSet, σ.symm i = i := by
    intro i hi
    conv_lhs => rw [← hfix i hi]
    simp
  have hσ' : ∀ i, w (σ.symm i) = z i := by
    intro i
    have := (hσ (σ.symm i)).symm
    simpa using this
  refine Finset.card_bij'
    (fun p _ => (⟨p.1.1 ∘ σ.symm, isDToOne_comp σ.symm.bijective p.1.2⟩, p.2))
    (fun p _ => (⟨p.1.1 ∘ σ, isDToOne_comp σ.bijective p.1.2⟩, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨π, x⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨-, hspec, hpull⟩ := hp
    rw [mem_specMaps_iff] at hspec
    refine ⟨Finset.mem_univ _, mem_specMaps_iff.2 fun k => ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · show π.1 (σ.symm (S.fst k)) = S.tgt k
        rw [hfix' _ (S.fst_mem_pairSet k)]; exact (hspec k).1
      · show π.1 (σ.symm (S.snd k)) = S.tgt k
        rw [hfix' _ (S.snd_mem_pairSet k)]; exact (hspec k).2
    · funext i
      show x (π.1 (σ.symm i)) = z i
      have : pullback π.1 x (σ.symm i) = w (σ.symm i) := by rw [hpull]
      rw [pullback_apply] at this
      rw [this, hσ' i]
  · rintro ⟨π, x⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨-, hspec, hpull⟩ := hp
    rw [mem_specMaps_iff] at hspec
    refine ⟨Finset.mem_univ _, mem_specMaps_iff.2 fun k => ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · show π.1 (σ (S.fst k)) = S.tgt k
        rw [hfix _ (S.fst_mem_pairSet k)]; exact (hspec k).1
      · show π.1 (σ (S.snd k)) = S.tgt k
        rw [hfix _ (S.snd_mem_pairSet k)]; exact (hspec k).2
    · funext i
      show x (π.1 (σ i)) = w i
      have : pullback π.1 x (σ i) = z (σ i) := by rw [hpull]
      rw [pullback_apply] at this
      rw [this, hσ i]
  · rintro ⟨π, x⟩ _
    simp [Function.comp_assoc]
  · rintro ⟨π, x⟩ _
    simp [Function.comp_assoc]

/-- The admissible `x` for a fixed `π` with `π(A) = B`: prescribed on `B`, prescribed
multiplicities off `B`. -/
def condXCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : ℕ :=
  (univ.filter fun x : LongCodePoint m n => (∀ j ∈ S.tgtSet, x j = specVal S z j)
    ∧ ∀ s, 2 * countOn S.tgtSetᶜ x s = countOn S.pairSetᶜ z s).card

/-- The pairs `(π, x)` with `π(A) = B` whose pull-back lies in the conditional colour class. -/
def condPairCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 ∈ condClass m S z).card

/-- **Membership in the conditional colour class, read on `x`.**  Given `π(A) = B`, the pull-back
`π⁻¹(x)` lies in the conditional class of `z` exactly when `x` is prescribed on `B` and has the
prescribed multiplicities off `B`. -/
theorem pullback_mem_condClass_iff {m : ℕ} [NeZero m] {n d : ℕ} {S : PairingSpec n d}
    {π : TwoToOne (Fin (2 * n)) (Fin n)} (hπ : π ∈ specMaps S) {z : LongCodePoint m (2 * n)}
    (hz : ∀ k, z (S.fst k) = z (S.snd k)) (x : LongCodePoint m n) :
    pullback π.1 x ∈ condClass m S z ↔ (∀ j ∈ S.tgtSet, x j = specVal S z j)
      ∧ ∀ s, 2 * countOn S.tgtSetᶜ x s = countOn S.pairSetᶜ z s := by
  rw [mem_condClass]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun s => ?_⟩
    · intro j hj
      obtain ⟨k, rfl⟩ := PairingSpec.mem_tgtSet.1 hj
      rw [specVal_tgt]
      have h3 := h1 (S.fst k) (S.fst_mem_pairSet k)
      rw [pullback_apply, (mem_specMaps_iff.1 hπ k).1] at h3
      exact h3
    · rw [← countOn_compl_pullback hπ x s]; exact h2 s
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun s => ?_⟩
    · rcases PairingSpec.mem_pairSet.1 hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [pullback_apply, (mem_specMaps_iff.1 hπ k).1, h1 _ (S.tgt_mem_tgtSet k), specVal_tgt]
      · rw [pullback_apply, (mem_specMaps_iff.1 hπ k).2, h1 _ (S.tgt_mem_tgtSet k), specVal_tgt]
        exact hz k
    · rw [countOn_compl_pullback hπ x s]; exact h2 s

/-- **Double count, by `π`.** -/
theorem condPairCount_eq_mul (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) (hz : ∀ k, z (S.fst k) = z (S.snd k)) :
    condPairCount m S z = (specMaps S).card * condXCount m S z := by
  classical
  rw [condPairCount, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      (∑ x : LongCodePoint m n,
          if π ∈ specMaps S ∧ pullback π.1 x ∈ condClass m S z then 1 else 0)
        = if π ∈ specMaps S then condXCount m S z else 0 := by
    intro π
    by_cases hπ : π ∈ specMaps S
    · rw [ite_eq_left hπ, condXCount, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine if_congr ?_ rfl rfl
      rw [and_iff_right hπ, pullback_mem_condClass_iff hπ hz]
    · rw [ite_eq_right hπ]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hπ h.1
  rw [Finset.sum_congr rfl fun π _ => hinner π, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]

/-- **Double count, by the pull-back.**  Every point of the conditional colour class is hit
equally often. -/
theorem condPairCount_eq_card_mul (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) :
    condPairCount m S z = (condClass m S z).card * specCount m S z := by
  classical
  have hmaps : ∀ p ∈ (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 ∈ condClass m S z),
      pullback p.1.1 p.2 ∈ condClass m S z := fun p hp => (Finset.mem_filter.1 hp).2.2
  rw [condPairCount, Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ w ∈ condClass m S z,
      ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 ∈ condClass m S z).filter
        fun p => pullback p.1.1 p.2 = w).card = specCount m S z := by
    intro w hw
    have hset : ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 ∈ condClass m S z).filter
        fun p => pullback p.1.1 p.2 = w)
        = univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          p.1 ∈ specMaps S ∧ pullback p.1.1 p.2 = w := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hw⟩, h2⟩
    rw [hset]
    exact specCount_eq_of_mem_condClass m S hw
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- **The conditional analogue of `TR19-141` Lemma A.5.**  The two double counts, combined. -/
theorem specCount_mul_card_condClass (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) (hz : ∀ k, z (S.fst k) = z (S.snd k)) :
    specCount m S z * (condClass m S z).card = (specMaps S).card * condXCount m S z := by
  rw [mul_comm, ← condPairCount_eq_card_mul, condPairCount_eq_mul m S z hz]

/-! ### The conditional closed form — the paper's display (2) -/

/-- `u_s` of the proof of Lemma 4.7: how many of the `d` pairs of `A` carry the symbol `s`. -/
def blockCount {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d) (z : LongCodePoint m (2 * n))
    (s : ZMod m) : ℕ :=
  countOn (univ : Finset (Fin d)) (fun k => z (S.fst k)) s

theorem sum_blockCount {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : ∑ s : ZMod m, blockCount S z s = d := by
  have h := sum_countOn (m := m) (univ : Finset (Fin d)) (fun k => z (S.fst k))
  simpa [blockCount] using h

theorem countOn_union {m : ℕ} [NeZero m] {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (h : Disjoint A B) (z : ι → ZMod m) (s : ZMod m) :
    countOn (A ∪ B) z s = countOn A z s + countOn B z s := by
  classical
  rw [countOn, countOn, countOn, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem countOn_image {m : ℕ} [NeZero m] {ι κ : Type*} [Fintype ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (z : κ → ZMod m) (s : ZMod m) :
    countOn (univ.image f) z s = countOn (univ : Finset ι) (fun k => z (f k)) s := by
  classical
  refine (Finset.card_bij (fun k _ => f k) ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hk.2⟩
  · intro k₁ _ k₂ _ h
    exact hf h
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi.1
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩, rfl⟩

/-- Inside the conditioned block, each symbol occurs an even number of times — twice `u_s`. -/
theorem countOn_pairSet {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z : LongCodePoint m (2 * n)} (hz : ∀ k, z (S.fst k) = z (S.snd k)) (s : ZMod m) :
    countOn S.pairSet z s = 2 * blockCount S z s := by
  classical
  have hdisj : Disjoint (univ.image S.fst) (univ.image S.snd) := by
    rw [Finset.disjoint_left]
    rintro i hi hi'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨k, rfl⟩ := hi
    obtain ⟨l, hl⟩ := hi'
    exact S.fst_ne_snd k l hl.symm
  have hsnd : countOn (univ : Finset (Fin d)) (fun k => z (S.snd k)) s = blockCount S z s := by
    rw [blockCount, countOn, countOn]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => by rw [hz k])
  rw [PairingSpec.pairSet, countOn_union hdisj, countOn_image S.fst_inj,
    countOn_image S.snd_inj, hsnd, blockCount, two_mul]

/-- The multiplicities of `z` *off* the conditioned block: `v_s - 2u_s`. -/
theorem countOn_compl_pairSet {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z : LongCodePoint m (2 * n)} (hz : ∀ k, z (S.fst k) = z (S.snd k)) (B : ZMod m → ℕ)
    (hB : ∀ s, symbolCount z s = 2 * B s) (s : ZMod m) :
    countOn S.pairSetᶜ z s = 2 * (B s - blockCount S z s) ∧ blockCount S z s ≤ B s := by
  have hsplit := countOn_add_countOn_compl S.pairSet z s
  rw [countOn_pairSet S hz s, countOn_univ_eq_symbolCount, hB s] at hsplit
  omega

theorem card_condClass_mul_prod_factorial {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) :
    (condClass m S z).card * ∏ s : ZMod m, (countOn S.pairSetᶜ z s)! = (2 * (n - d))! := by
  have hsum : ∑ s : ZMod m, countOn S.pairSetᶜ z s = S.pairSetᶜ.card := sum_countOn _ z
  have h := card_prescribed_mul_prod_factorial (m := m) S.pairSet z
    (fun s => countOn S.pairSetᶜ z s) (condClass m S z) (fun _ => mem_condClass) hsum
  rwa [S.card_compl_pairSet] at h

theorem condXCount_mul_prod_factorial {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) (C : ZMod m → ℕ)
    (hC : ∀ s, countOn S.pairSetᶜ z s = 2 * C s) :
    condXCount m S z * ∏ s : ZMod m, (C s)! = (n - d)! := by
  have hmem : ∀ x : LongCodePoint m n,
      x ∈ (univ.filter fun x : LongCodePoint m n =>
        (∀ j ∈ S.tgtSet, x j = specVal S z j)
          ∧ ∀ s, 2 * countOn S.tgtSetᶜ x s = countOn S.pairSetᶜ z s)
      ↔ ((∀ j ∈ S.tgtSet, x j = specVal S z j) ∧ ∀ s, countOn S.tgtSetᶜ x s = C s) := by
    intro x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨h1, fun s => ?_⟩
      have h3 := h2 s
      rw [hC s] at h3
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.mem_univ _, h1, fun s => by rw [h2 s, hC s]⟩
  have hsum : ∑ s : ZMod m, C s = S.tgtSetᶜ.card := by
    have h2 : ∑ s : ZMod m, countOn S.pairSetᶜ z s = S.pairSetᶜ.card := sum_countOn _ z
    have h3 : ∑ s : ZMod m, 2 * C s = 2 * ∑ s : ZMod m, C s := by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun s _ => hC s, h3, S.card_compl_pairSet] at h2
    rw [S.card_compl_tgtSet]
    omega
  have h := card_prescribed_mul_prod_factorial (m := m) S.tgtSet (specVal S z) C _ hmem hsum
  rwa [S.card_compl_tgtSet] at h

/-- **`TR19-141` Lemma 4.7, display (2)**, cross-multiplied and division-free.  The conditional
pull-back count obeys the *same* law as the unconditional one, one size down: with
`v_s = 2 b_s` the multiplicities of `z` and `u_s` those inside the conditioned block,

`specCount · (2(n-d))! · ∏ (b_s - u_s)! = |specMaps| · (n-d)! · ∏ (2(b_s - u_s))!`. -/
theorem specCount_mul_factorial {m : ℕ} [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z : LongCodePoint m (2 * n)} (hz : ∀ k, z (S.fst k) = z (S.snd k)) (B : ZMod m → ℕ)
    (hB : ∀ s, symbolCount z s = 2 * B s) :
    specCount m S z * ((2 * (n - d))! * ∏ s : ZMod m, (B s - blockCount S z s)!)
      = (specMaps S).card * ((n - d)! * ∏ s : ZMod m, (2 * (B s - blockCount S z s))!) := by
  classical
  set C : ZMod m → ℕ := fun s => B s - blockCount S z s with hCdef
  have hC : ∀ s, countOn S.pairSetᶜ z s = 2 * C s :=
    fun s => (countOn_compl_pairSet S hz B hB s).1
  have h1 : (condClass m S z).card * ∏ s : ZMod m, (2 * C s)! = (2 * (n - d))! := by
    have := card_condClass_mul_prod_factorial (m := m) S z
    rwa [Finset.prod_congr rfl fun s _ => by rw [hC s]] at this
  have h2 : condXCount m S z * ∏ s : ZMod m, (C s)! = (n - d)! := condXCount_mul_prod_factorial S z C hC
  have hkey := specCount_mul_card_condClass m S z hz
  calc specCount m S z * ((2 * (n - d))! * ∏ s : ZMod m, (C s)!)
      = (specCount m S z * (condClass m S z).card)
          * ((∏ s : ZMod m, (2 * C s)!) * ∏ s : ZMod m, (C s)!) := by rw [← h1]; ring
    _ = ((specMaps S).card * condXCount m S z)
          * ((∏ s : ZMod m, (2 * C s)!) * ∏ s : ZMod m, (C s)!) := by rw [hkey]
    _ = (specMaps S).card * ((condXCount m S z * ∏ s : ZMod m, (C s)!)
          * ∏ s : ZMod m, (2 * C s)!) := by ring
    _ = (specMaps S).card * ((n - d)! * ∏ s : ZMod m, (2 * C s)!) := by rw [h2]

/-! ### Degenerate points -/

theorem specCount_le_pullbackCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) : specCount m S z ≤ pullbackCount m n z := by
  classical
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.2⟩

/-- The counting version of `specMaps_subset_reindex`: a weaker conditioning admits more
pull-backs. -/
theorem specCount_le_reindex (m : ℕ) [NeZero m] {n d e : ℕ} (S : PairingSpec n d)
    (σ : Fin e → Fin d) (hσ : Function.Injective σ) (z : LongCodePoint m (2 * n)) :
    specCount m S z ≤ specCount m (S.reindex σ hσ) z := by
  classical
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, specMaps_subset_reindex S σ hσ hp.2.1, hp.2.2⟩

/-- If the two coordinates of a conditioned pair carry different symbols, no `π` with `π(A) = B`
can produce `z`. -/
theorem specCount_eq_zero_of_ne (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z : LongCodePoint m (2 * n)} {k : Fin d} (hk : z (S.fst k) ≠ z (S.snd k)) :
    specCount m S z = 0 := by
  classical
  rw [specCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨π, x⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨-, hspec, hpull⟩ := hp
  refine hk ?_
  have h1 : pullback π.1 x (S.fst k) = z (S.fst k) := by rw [hpull]
  have h2 : pullback π.1 x (S.snd k) = z (S.snd k) := by rw [hpull]
  rw [pullback_apply, (mem_specMaps_iff.1 hspec k).1] at h1
  rw [pullback_apply, (mem_specMaps_iff.1 hspec k).2] at h2
  rw [← h1, ← h2]

theorem pullbackDistSpec_eq_zero_of_specCount (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    {z : LongCodePoint m (2 * n)} (h : specCount m S z = 0) : pullbackDistSpec m S z = 0 := by
  rw [pullbackDistSpec_eq_specCount, h, Nat.cast_zero, zero_div]

/-! ### `TR19-141` Lemma 4.7 — the arithmetic step

Lemma A.3 is applied twice: once to the numerators (total `n`, parts `b_s`, `κ` irrelevant) and
once to the denominators (total `2n`, parts `2b_s`, `κ = 20m`).  The typicality hypothesis
`2n ≤ 20 m v_s` is exactly what determines `κ`. -/
theorem factorial_ineq_of_typical (m : ℕ) [NeZero m] (n d : ℕ) (B u : ZMod m → ℕ)
    (hu : ∀ s, u s ≤ B s) (hBn : ∀ s, B s ≤ n) (hsumu : ∑ s : ZMod m, u s = d)
    (htyp : ∀ s, 2 * n ≤ 20 * m * (2 * B s)) (hn : 40 * m * d ≤ n) :
    ((n - d)! * ∏ s : ZMod m, (2 * (B s - u s))!) * ((2 * n)! * ∏ s : ZMod m, (B s)!)
      ≤ 2 ^ d * (40 * m) ^ (2 * d)
        * ((n ! * ∏ s : ZMod m, (B s - u s)!) * ((2 * (n - d))! * ∏ s : ZMod m, (2 * B s)!)) := by
  classical
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h2d : 2 * d ≤ n := by nlinarith
  -- Lemma A.3, upper half, on the numerators
  have hup : (n - d)! * ∏ s : ZMod m, (B s)!
      ≤ 2 ^ d * (n ! * ∏ s : ZMod m, (B s - u s)!) :=
    factorial_mul_prod_factorial_le n d B u hu hBn hsumu h2d
  -- Lemma A.3, lower half, on the denominators
  have hsum2u : ∑ s : ZMod m, 2 * u s = 2 * d := by rw [← Finset.mul_sum, hsumu]
  have hN : 2 * (20 * m) * (2 * d) ≤ 2 * n := by nlinarith
  have hdown0 : (2 * n)! * ∏ s : ZMod m, (2 * B s - 2 * u s)!
      ≤ (2 * (20 * m)) ^ (2 * d) * ((2 * n - 2 * d)! * ∏ s : ZMod m, (2 * B s)!) :=
    factorial_mul_prod_factorial_ge (2 * n) (2 * d) (20 * m) (fun s => 2 * B s)
      (fun s => 2 * u s) (by omega) (fun s => Nat.mul_le_mul_left 2 (hu s))
      (fun s => htyp s) hsum2u hN
  have hrw1 : ∀ s : ZMod m, 2 * B s - 2 * u s = 2 * (B s - u s) := fun s => by omega
  have hrw2 : 2 * n - 2 * d = 2 * (n - d) := by omega
  have hrw3 : 2 * (20 * m) = 40 * m := by ring
  rw [Finset.prod_congr rfl fun s _ => by rw [hrw1 s], hrw2, hrw3] at hdown0
  calc ((n - d)! * ∏ s : ZMod m, (2 * (B s - u s))!) * ((2 * n)! * ∏ s : ZMod m, (B s)!)
      = ((n - d)! * ∏ s : ZMod m, (B s)!)
          * ((2 * n)! * ∏ s : ZMod m, (2 * (B s - u s))!) := by ring
    _ ≤ (2 ^ d * (n ! * ∏ s : ZMod m, (B s - u s)!))
          * ((40 * m) ^ (2 * d) * ((2 * (n - d))! * ∏ s : ZMod m, (2 * B s)!)) :=
        Nat.mul_le_mul hup hdown0
    _ = 2 ^ d * (40 * m) ^ (2 * d)
          * ((n ! * ∏ s : ZMod m, (B s - u s)!)
            * ((2 * (n - d))! * ∏ s : ZMod m, (2 * B s)!)) := by ring

/-- The real-arithmetic shape of Lemma 4.7: a conditional count `N` obeying `N·P = K·Q` is at
most `C` times an unconditional one `R/T` as soon as `Q·T ≤ C·R·P`.  (`K = 0` — no `π` at all
realizes the conditioning — is allowed, and then the conditional probability is `0` by the
division-by-zero convention.) -/
theorem div_le_div_of_cross {N K P Q R T M C : ℝ} (hP : 0 < P) (hR : 0 < R) (hT : 0 < T)
    (hM : 0 < M) (hK : 0 ≤ K) (hC : 0 ≤ C) (hspec : N * P = K * Q) (hineq : Q * T ≤ C * (R * P)) :
    N / (K * M) ≤ C * (R / T / M) := by
  have hRHS : 0 ≤ C * (R / T / M) := by positivity
  rcases eq_or_lt_of_le hK with hK0 | hK0
  · rw [← hK0, zero_mul, div_zero]; exact hRHS
  · rw [show C * (R / T / M) = C * R / (T * M) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (K * M) * (Q * T) ≤ (K * M) * (C * (R * P)) :=
      mul_le_mul_of_nonneg_left hineq (by positivity)
    have h3 : N * (T * M) * P = (K * M) * (Q * T) := by linear_combination (T * M) * hspec
    have h4 : (K * M) * (C * (R * P)) = C * R * (K * M) * P := by ring
    have hgoalP : N * (T * M) * P ≤ C * R * (K * M) * P := by linarith
    exact le_of_mul_le_mul_right hgoalP hP

/-- **`TR19-141` Lemma 4.7 for `n` large**, for a general alphabet of size `m`.  On a *typical*
point — one in which every symbol occurs at least `2n/(20m)` times — the conditional pull-back law
is at most `2^d (40m)^{2d}` times the unconditional one.

The hypothesis `40 m d ≤ n` is the paper's "for large enough `n`" in Lemma A.3, made explicit;
`pullbackDistSpec_le_pullbackDist` below removes it by absorbing the finitely many small `n` into
the constant. -/
theorem pullbackDistSpec_le_of_typical (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) (htyp : ∀ s, 2 * n ≤ 20 * m * symbolCount z s)
    (hn : 40 * m * d ≤ n) :
    pullbackDistSpec m S z ≤ ((2 ^ d * (40 * m) ^ (2 * d) : ℕ) : ℝ) * pullbackDist m n z := by
  classical
  have hCnn : (0:ℝ) ≤ ((2 ^ d * (40 * m) ^ (2 * d) : ℕ) : ℝ) := by positivity
  have hνnn : 0 ≤ pullbackDist m n z := by unfold pullbackDist; positivity
  by_cases heven : ∀ s, 2 ∣ symbolCount z s
  · -- the point has even multiplicities: the main case
    set B : ZMod m → ℕ := fun s => symbolCount z s / 2 with hBdef
    have hB : ∀ s, symbolCount z s = 2 * B s := fun s => (Nat.mul_div_cancel' (heven s)).symm
    by_cases hz : ∀ k, z (S.fst k) = z (S.snd k)
    · -- the conditioned pairs are monochromatic: the main case
      have hu : ∀ s, blockCount S z s ≤ B s :=
        fun s => (countOn_compl_pairSet S hz B hB s).2
      have hsumB : ∑ s : ZMod m, B s = n := by
        have h1 : ∑ s : ZMod m, symbolCount z s = 2 * n := sum_symbolCount z
        have h2 : ∑ s : ZMod m, 2 * B s = 2 * ∑ s : ZMod m, B s := by rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun s _ => hB s, h2] at h1
        omega
      have hBn : ∀ s, B s ≤ n := by
        intro s
        rw [← hsumB]
        exact Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have htyp' : ∀ s, 2 * n ≤ 20 * m * (2 * B s) := fun s => by rw [← hB s]; exact htyp s
      have hineq := factorial_ineq_of_typical m n d B (blockCount S z) hu hBn
        (sum_blockCount S z) htyp' hn
      have hspec := specCount_mul_factorial S hz B hB
      -- pass to `ℝ`
      have hspecR : (specCount m S z : ℝ)
            * (((2 * (n - d))! : ℝ) * ∏ s : ZMod m, ((B s - blockCount S z s)! : ℝ))
          = ((specMaps S).card : ℝ)
            * (((n - d)! : ℝ) * ∏ s : ZMod m, ((2 * (B s - blockCount S z s))! : ℝ)) := by
        exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hspec
      have hineq' : ((n - d)! * ∏ s : ZMod m, (2 * (B s - blockCount S z s))!)
            * ((2 * n)! * ∏ s : ZMod m, (B s)!)
          ≤ 2 ^ d * (40 * m) ^ (2 * d)
            * ((n ! * ∏ s : ZMod m, (2 * B s)!)
              * ((2 * (n - d))! * ∏ s : ZMod m, (B s - blockCount S z s)!)) :=
        hineq.trans (le_of_eq (by ring))
      have hineqR : (((n - d)! : ℝ) * ∏ s : ZMod m, ((2 * (B s - blockCount S z s))! : ℝ))
            * (((2 * n)! : ℝ) * ∏ s : ZMod m, ((B s)! : ℝ))
          ≤ ((2 ^ d * (40 * m) ^ (2 * d) : ℕ) : ℝ)
            * (((n ! : ℝ) * ∏ s : ZMod m, ((2 * B s)! : ℝ))
              * (((2 * (n - d))! : ℝ) * ∏ s : ZMod m, ((B s - blockCount S z s)! : ℝ))) := by
        exact_mod_cast hineq'
      have hfacP : ∀ N : ℕ, (0:ℝ) < (N ! : ℝ) := fun N => by exact_mod_cast N.factorial_pos
      have hprodP : ∀ C : ZMod m → ℕ, (0:ℝ) < ∏ s : ZMod m, ((C s)! : ℝ) :=
        fun C => Finset.prod_pos fun s _ => hfacP (C s)
      have hm0 : (0:ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      rw [pullbackDistSpec_eq_specCount, card_longCodePoint, Nat.cast_pow,
        pullbackDist_eq_factorial_ratio z B hB]
      exact div_le_div_of_cross (mul_pos (hfacP _) (hprodP fun s => B s - blockCount S z s))
        (mul_pos (hfacP _) (hprodP fun s => 2 * B s))
        (mul_pos (hfacP _) (hprodP fun s => B s)) (pow_pos hm0 n)
        (Nat.cast_nonneg _) hCnn hspecR hineqR
    · -- some conditioned pair is bichromatic: `μ_cond` vanishes
      push Not at hz
      obtain ⟨k, hk⟩ := hz
      rw [pullbackDistSpec_eq_zero_of_specCount m S (specCount_eq_zero_of_ne m S hk)]
      exact mul_nonneg hCnn hνnn
  · -- some multiplicity is odd: both laws vanish
    push Not at heven
    obtain ⟨s, hs⟩ := heven
    have h0 : specCount m S z = 0 :=
      Nat.le_zero.1 ((specCount_le_pullbackCount m S z).trans
        (le_of_eq (pullbackCount_eq_zero_of_odd z s hs)))
    rw [pullbackDistSpec_eq_zero_of_specCount m S h0]
    exact mul_nonneg hCnn hνnn

/-! ### Removing the "for large enough `n`"

Lemma A.3 — and hence `pullbackDistSpec_le_of_typical` — needs `n` large in terms of `d` and `m`.
There are only finitely many smaller `n`, and on those the crude bound
`μ_cond ≤ |S_{2n,n}| · ν` (below) is enough, because `|S_{2n,n}| ≤ n^{2n} ≤ (40md)^{80md}` there.
So the constant of Lemma 4.7 can be taken uniform in `n` after all. -/

/-- A crude but unconditional bound: the conditional law is at most `|S_{2n,n}|` times the
unconditional one.  (Both sides are `0` when no `π` realizes the conditioning.) -/
theorem pullbackDistSpec_le_card_mul (m : ℕ) [NeZero m] {n d : ℕ} (S : PairingSpec n d)
    (z : LongCodePoint m (2 * n)) :
    pullbackDistSpec m S z
      ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * pullbackDist m n z := by
  classical
  have hm0 : (0:ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hM : (0:ℝ) < (m : ℝ) ^ n := pow_pos hm0 n
  have hcardS : (0:ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [pullbackDistSpec_eq_specCount, card_longCodePoint, Nat.cast_pow, pullbackDist_eq_count,
    card_longCodePoint, Nat.cast_pow]
  have hRHS : (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * ((pullbackCount m n z : ℝ)
            / ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (m : ℝ) ^ n))
      = (pullbackCount m n z : ℝ) / (m : ℝ) ^ n := by
    field_simp
  rw [hRHS]
  rcases Nat.eq_zero_or_pos ((specMaps S).card) with hK | hK
  · rw [hK]
    simp only [Nat.cast_zero, zero_mul, div_zero]
    positivity
  · have h1 : (specCount m S z : ℝ) ≤ (pullbackCount m n z : ℝ) := by
      exact_mod_cast specCount_le_pullbackCount m S z
    have h2 : (1:ℝ) ≤ ((specMaps S).card : ℝ) := by exact_mod_cast hK
    have hKpos : (0:ℝ) < ((specMaps S).card : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) hM]
    have hpc : (0:ℝ) ≤ (pullbackCount m n z : ℝ) := Nat.cast_nonneg _
    have hA : (specCount m S z : ℝ) * (m : ℝ) ^ n ≤ (pullbackCount m n z : ℝ) * (m : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right h1 hM.le
    have hMK : (m : ℝ) ^ n ≤ ((specMaps S).card : ℝ) * (m : ℝ) ^ n := by nlinarith
    have hB : (pullbackCount m n z : ℝ) * (m : ℝ) ^ n
        ≤ (pullbackCount m n z : ℝ) * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hMK hpc
    linarith

/-- `|S_{2n,n}| ≤ n^{2n}`. -/
theorem card_twoToOne_le (n : ℕ) :
    Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) ≤ n ^ (2 * n) := by
  classical
  have h1 : Fintype.card (TwoToOne (Fin (2 * n)) (Fin n))
      ≤ Fintype.card (Fin (2 * n) → Fin n) := Fintype.card_subtype_le _
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1

/-- **`TR19-141` Lemma 4.7**, for a general alphabet of size `m`.  On a *typical* point — one in
which every symbol occurs at least `2n/(20m)` times — the conditional pull-back law is at most a
constant times the unconditional one, the constant depending only on `d` and `m`.

The paper's Lemma 4.7 is the case `m = (alphabet size)² `: a *pair* `(z₁, z₂) ∈ ([m]^{2n})²` drawn
by pulling back a pair `(x₁, x₂)` is a single point of `([m]×[m])^{2n}` drawn by pulling back a
single point of `([m]×[m])^n`, and the paper's typicality "each of the `m²` patterns occurs at
least `2n/(20m²)` times" is this statement's hypothesis at alphabet size `m²`. -/
theorem pullbackDistSpec_le_pullbackDist (m : ℕ) [NeZero m] (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : PairingSpec n d) (z : LongCodePoint m (2 * n)),
      (∀ s : ZMod m, 2 * n ≤ 20 * m * symbolCount z s) →
      pullbackDistSpec m S z ≤ C * pullbackDist m n z := by
  classical
  have hm1 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hC1 : (0:ℝ) < ((2 ^ d * (40 * m) ^ (2 * d) : ℕ) : ℝ) := by
    have hb : 0 < 40 * m := by omega
    have : 0 < 2 ^ d * (40 * m) ^ (2 * d) :=
      Nat.mul_pos (pow_pos (by norm_num) d) (pow_pos hb (2 * d))
    exact_mod_cast this
  have hC2 : (0:ℝ) ≤ (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((2 ^ d * (40 * m) ^ (2 * d) : ℕ) : ℝ) + (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ),
    by linarith, ?_⟩
  intro n S z htyp
  have hνnn : 0 ≤ pullbackDist m n z := by unfold pullbackDist; positivity
  by_cases hn : 40 * m * d ≤ n
  · have h := pullbackDistSpec_le_of_typical m S z htyp hn
    nlinarith
  · -- `n` is small: `d ≥ 1` and `n < 40 m d`, so `|S_{2n,n}| ≤ (40md)^{80md}`
    push Not at hn
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hd, Nat.mul_zero] at hn; omega
      · exact hd
    have hbase : 1 ≤ 40 * m * d := Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) hd1
    have hnle : n ≤ 40 * m * d := le_of_lt hn
    have hexp : 2 * n ≤ 80 * m * d :=
      calc 2 * n ≤ 2 * (40 * m * d) := Nat.mul_le_mul_left 2 hnle
        _ = 80 * m * d := by ring
    have hcard : Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) ≤ (40 * m * d) ^ (80 * m * d) := by
      refine (card_twoToOne_le n).trans ?_
      exact (Nat.pow_le_pow_left hnle (2 * n)).trans (Nat.pow_le_pow_right hbase hexp)
    have hcardR : (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        ≤ (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ) := by exact_mod_cast hcard
    have h := pullbackDistSpec_le_card_mul m S z
    nlinarith

/-! ### `TR19-141` Lemma 4.7, spec-to-spec — the form Lemma 4.8 needs

Lemma 4.8, read as in `ERRATA.md` E20, compares two *conditional* laws: `μ_cond(S)` against
`μ_cond(S₀)`, where `S₀` carries only the pre-defined pair.  The **unconditional** `μ` cannot serve
as an intermediate, because the reverse comparison `μ ≤ C · μ_cond(S₀)` is *false*:
`μ_cond(S₀)(z) = 0` whenever `z (S₀.fst 0) ≠ z (S₀.snd 0)` (`specCount_eq_zero_of_ne`), while
`μ(z) > 0` at such a `z`.  What *is* true is that each conditional law is comparable to `μ` on a
typical point — one in each direction — and that the two comparisons compose, because the
degenerate `z` are killed by the *finer* specification `S` as well.  That composition is
`pullbackDistSpec_le_reindex_of_typical`, and it is the Lemma 4.7 input to Lemma 4.8. -/

/-- **Lemma A.3 the other way round.**  The mirror image of `factorial_ineq_of_typical`, with the
two halves of Lemma A.3 exchanged: the *lower* half on the `n`-side and the *upper* half on the
`2n`-side.  Cross-multiplied, it says `μ ≤ (40m)^e 2^{2e} · μ_cond` on a typical point — the
reverse of Lemma 4.7, which is what the spec-to-spec comparison needs at the coarser
specification. -/
theorem factorial_ineq_of_typical_rev (m : ℕ) [NeZero m] (n e : ℕ) (B u : ZMod m → ℕ)
    (hu : ∀ s, u s ≤ B s) (hBn : ∀ s, B s ≤ n) (hsumu : ∑ s : ZMod m, u s = e)
    (htyp : ∀ s, 2 * n ≤ 20 * m * (2 * B s)) (hn : 40 * m * e ≤ n) :
    (n ! * ∏ s : ZMod m, (2 * B s)!) * ((2 * (n - e))! * ∏ s : ZMod m, (B s - u s)!)
      ≤ (40 * m) ^ e * 2 ^ (2 * e)
        * (((n - e)! * ∏ s : ZMod m, (2 * (B s - u s))!)
            * ((2 * n)! * ∏ s : ZMod m, (B s)!)) := by
  classical
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h2e : 2 * e ≤ n := by nlinarith
  have hAN : ∀ s, n ≤ 20 * m * B s := by
    intro s
    have h := htyp s
    have h2 : 20 * m * (2 * B s) = 2 * (20 * m * B s) := by ring
    omega
  -- Lemma A.3, lower half, on the `n`-side
  have hup : n ! * ∏ s : ZMod m, (B s - u s)!
      ≤ (2 * (20 * m)) ^ e * ((n - e)! * ∏ s : ZMod m, (B s)!) :=
    factorial_mul_prod_factorial_ge n e (20 * m) B u (by omega) hu hAN hsumu
      (by have h : 2 * (20 * m) * e = 40 * m * e := by ring
          omega)
  -- Lemma A.3, upper half, on the `2n`-side
  have hsum2u : ∑ s : ZMod m, 2 * u s = 2 * e := by rw [← Finset.mul_sum, hsumu]
  have hdown : (2 * n - 2 * e)! * ∏ s : ZMod m, (2 * B s)!
      ≤ 2 ^ (2 * e) * ((2 * n)! * ∏ s : ZMod m, (2 * B s - 2 * u s)!) :=
    factorial_mul_prod_factorial_le (2 * n) (2 * e) (fun s => 2 * B s) (fun s => 2 * u s)
      (fun s => Nat.mul_le_mul_left 2 (hu s)) (fun s => by have := hBn s; omega) hsum2u (by omega)
  have hrw1 : ∀ s : ZMod m, 2 * B s - 2 * u s = 2 * (B s - u s) := fun s => by omega
  have hrw2 : 2 * n - 2 * e = 2 * (n - e) := by omega
  simp only [hrw1, hrw2] at hdown
  calc (n ! * ∏ s : ZMod m, (2 * B s)!) * ((2 * (n - e))! * ∏ s : ZMod m, (B s - u s)!)
      = (n ! * ∏ s : ZMod m, (B s - u s)!)
          * ((2 * (n - e))! * ∏ s : ZMod m, (2 * B s)!) := by ring
    _ ≤ ((2 * (20 * m)) ^ e * ((n - e)! * ∏ s : ZMod m, (B s)!))
          * (2 ^ (2 * e) * ((2 * n)! * ∏ s : ZMod m, (2 * (B s - u s))!)) :=
        Nat.mul_le_mul hup hdown
    _ = (40 * m) ^ e * 2 ^ (2 * e)
          * (((n - e)! * ∏ s : ZMod m, (2 * (B s - u s))!)
              * ((2 * n)! * ∏ s : ZMod m, (B s)!)) := by
        rw [show 2 * (20 * m) = 40 * m from by ring]; ring

/-- **The two Lemma A.3 comparisons composed.**  In the notation of `specCount_mul_factorial`
(`specCount · P = |specMaps| · Q`), this is `Q_d · P_e ≤ C · (Q_e · P_d)`: the conditional law at
a `d`-pair specification against the conditional law at an `e`-pair one, on a typical point.  The
unconditional `T = (2n)! ∏ (B s)!` is the intermediate and cancels. -/
theorem factorial_ineq_spec_pair (m : ℕ) [NeZero m] (n d e : ℕ) (B u v : ZMod m → ℕ)
    (hu : ∀ s, u s ≤ B s) (hv : ∀ s, v s ≤ B s) (hBn : ∀ s, B s ≤ n)
    (hsumu : ∑ s : ZMod m, u s = d) (hsumv : ∑ s : ZMod m, v s = e)
    (htyp : ∀ s, 2 * n ≤ 20 * m * (2 * B s)) (hnd : 40 * m * d ≤ n) (hne : 40 * m * e ≤ n) :
    ((n - d)! * ∏ s : ZMod m, (2 * (B s - u s))!)
        * ((2 * (n - e))! * ∏ s : ZMod m, (B s - v s)!)
      ≤ 2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e))
        * (((n - e)! * ∏ s : ZMod m, (2 * (B s - v s))!)
            * ((2 * (n - d))! * ∏ s : ZMod m, (B s - u s)!)) := by
  classical
  have h1 : ((n - d)! * ∏ s : ZMod m, (2 * (B s - u s))!)
        * ((2 * n)! * ∏ s : ZMod m, (B s)!)
      ≤ 2 ^ d * (40 * m) ^ (2 * d)
        * ((n ! * ∏ s : ZMod m, (2 * B s)!)
            * ((2 * (n - d))! * ∏ s : ZMod m, (B s - u s)!)) := by
    have h := factorial_ineq_of_typical m n d B u hu hBn hsumu htyp hnd
    calc ((n - d)! * ∏ s : ZMod m, (2 * (B s - u s))!)
          * ((2 * n)! * ∏ s : ZMod m, (B s)!)
        ≤ 2 ^ d * (40 * m) ^ (2 * d)
            * ((n ! * ∏ s : ZMod m, (B s - u s)!)
                * ((2 * (n - d))! * ∏ s : ZMod m, (2 * B s)!)) := h
      _ = 2 ^ d * (40 * m) ^ (2 * d)
            * ((n ! * ∏ s : ZMod m, (2 * B s)!)
                * ((2 * (n - d))! * ∏ s : ZMod m, (B s - u s)!)) := by ring
  have h2 := factorial_ineq_of_typical_rev m n e B v hv hBn hsumv htyp hne
  have hTpos : 0 < (2 * n)! * ∏ s : ZMod m, (B s)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun s _ => Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hTpos
  set Qd := (n - d)! * ∏ s : ZMod m, (2 * (B s - u s))! with hQd
  set Pd := (2 * (n - d))! * ∏ s : ZMod m, (B s - u s)! with hPd
  set Qe := (n - e)! * ∏ s : ZMod m, (2 * (B s - v s))! with hQe
  set Pe := (2 * (n - e))! * ∏ s : ZMod m, (B s - v s)! with hPe
  set R := n ! * ∏ s : ZMod m, (2 * B s)! with hR
  set T := (2 * n)! * ∏ s : ZMod m, (B s)! with hT
  calc Qd * Pe * T = Qd * T * Pe := by ring
    _ ≤ 2 ^ d * (40 * m) ^ (2 * d) * (R * Pd) * Pe := Nat.mul_le_mul_right _ h1
    _ = 2 ^ d * (40 * m) ^ (2 * d) * Pd * (R * Pe) := by ring
    _ ≤ 2 ^ d * (40 * m) ^ (2 * d) * Pd * ((40 * m) ^ e * 2 ^ (2 * e) * (Qe * T)) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e)) * (Qe * Pd) * T := by ring

/-- The real-arithmetic shape of the spec-to-spec comparison: two conditional counts `N`, `N'`
obeying `N·P = K·Q` and `N'·P' = K'·Q'`, with `K ≤ K'` (the finer conditioning admits fewer maps),
are compared by the single cross inequality `Q·P' ≤ C·(Q'·P)`.  `K = 0` — no `π` realizes the
finer conditioning — is allowed, and then the left-hand side is `0` by the division-by-zero
convention. -/
theorem div_le_div_of_cross_pair {N K P Q N' K' P' Q' M C : ℝ} (hP : 0 < P) (hP' : 0 < P')
    (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K) (hKK' : K ≤ K') (hQ' : 0 ≤ Q')
    (hspec : N * P = K * Q) (hspec' : N' * P' = K' * Q') (hcross : Q * P' ≤ C * (Q' * P)) :
    N / (K * M) ≤ C * (N' / (K' * M)) := by
  have hK' : 0 ≤ K' := le_trans hK hKK'
  have hN' : 0 ≤ N' := by
    have h0 : 0 ≤ N' * P' := by rw [hspec']; exact mul_nonneg hK' hQ'
    nlinarith
  have hRHS : 0 ≤ C * (N' / (K' * M)) :=
    mul_nonneg hC (div_nonneg hN' (mul_nonneg hK' hM.le))
  rcases eq_or_lt_of_le hK with hK0 | hK0
  · have hN : N = 0 := by
      have h0 : N * P = 0 := by rw [hspec, ← hK0, zero_mul]
      exact (mul_eq_zero.1 h0).resolve_right (ne_of_gt hP)
    rw [hN, ← hK0, zero_mul, zero_div]
    exact hRHS
  · have hK'0 : 0 < K' := lt_of_lt_of_le hK0 hKK'
    have e1 : N / (K * M) = Q / (P * M) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination M * hspec
    have e2 : N' / (K' * M) = Q' / (P' * M) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination M * hspec'
    rw [e1, e2, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcross, hM.le]

/-- **`TR19-141` Lemma 4.7, spec-to-spec, for `n` large.**  On a *typical* point, the conditional
pull-back law of a specification is at most a constant times that of any sub-specification.  This
— and **not** `pullbackDistSpec_le_pullbackDist` — is the Lemma 4.7 input to Lemma 4.8, which
compares two conditional laws; see the section note above for why the unconditional law cannot be
the intermediate. -/
theorem pullbackDistSpec_le_reindex_of_typical (m : ℕ) [NeZero m] {n d e : ℕ}
    (S : PairingSpec n d) (σ : Fin e → Fin d) (hσ : Function.Injective σ)
    (z : LongCodePoint m (2 * n)) (htyp : ∀ s, 2 * n ≤ 20 * m * symbolCount z s)
    (hn : 40 * m * d ≤ n) :
    pullbackDistSpec m S z
      ≤ ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e)) : ℕ) : ℝ)
        * pullbackDistSpec m (S.reindex σ hσ) z := by
  classical
  have hed : e ≤ d := by simpa using Fintype.card_le_of_injective σ hσ
  have hne : 40 * m * e ≤ n := le_trans (Nat.mul_le_mul_left _ hed) hn
  have hCnn : (0:ℝ) ≤ ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hnn : 0 ≤ pullbackDistSpec m (S.reindex σ hσ) z := pullbackDistSpec_nonneg m _ z
  by_cases heven : ∀ s, 2 ∣ symbolCount z s
  · set B : ZMod m → ℕ := fun s => symbolCount z s / 2 with hBdef
    have hB : ∀ s, symbolCount z s = 2 * B s := fun s => (Nat.mul_div_cancel' (heven s)).symm
    by_cases hz : ∀ k, z (S.fst k) = z (S.snd k)
    · -- the main case
      have hz' : ∀ k, z ((S.reindex σ hσ).fst k) = z ((S.reindex σ hσ).snd k) := fun k => hz (σ k)
      have hu : ∀ s, blockCount S z s ≤ B s :=
        fun s => (countOn_compl_pairSet S hz B hB s).2
      have hv : ∀ s, blockCount (S.reindex σ hσ) z s ≤ B s :=
        fun s => (countOn_compl_pairSet (S.reindex σ hσ) hz' B hB s).2
      have hsumB : ∑ s : ZMod m, B s = n := by
        have h1 : ∑ s : ZMod m, symbolCount z s = 2 * n := sum_symbolCount z
        have h2 : ∑ s : ZMod m, 2 * B s = 2 * ∑ s : ZMod m, B s := by rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun s _ => hB s, h2] at h1
        omega
      have hBn : ∀ s, B s ≤ n := by
        intro s
        rw [← hsumB]
        exact Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have htyp' : ∀ s, 2 * n ≤ 20 * m * (2 * B s) := fun s => by rw [← hB s]; exact htyp s
      have hcross := factorial_ineq_spec_pair m n d e B (blockCount S z)
        (blockCount (S.reindex σ hσ) z) hu hv hBn (sum_blockCount S z)
        (sum_blockCount (S.reindex σ hσ) z) htyp' hn hne
      have hspec := specCount_mul_factorial S hz B hB
      have hspec' := specCount_mul_factorial (S.reindex σ hσ) hz' B hB
      have hspecR : (specCount m S z : ℝ)
            * (((2 * (n - d))! : ℝ) * ∏ s : ZMod m, ((B s - blockCount S z s)! : ℝ))
          = ((specMaps S).card : ℝ)
            * (((n - d)! : ℝ) * ∏ s : ZMod m, ((2 * (B s - blockCount S z s))! : ℝ)) := by
        exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hspec
      have hspecR' : (specCount m (S.reindex σ hσ) z : ℝ)
            * (((2 * (n - e))! : ℝ)
                * ∏ s : ZMod m, ((B s - blockCount (S.reindex σ hσ) z s)! : ℝ))
          = ((specMaps (S.reindex σ hσ)).card : ℝ)
            * (((n - e)! : ℝ)
                * ∏ s : ZMod m, ((2 * (B s - blockCount (S.reindex σ hσ) z s))! : ℝ)) := by
        exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hspec'
      have hcrossR : (((n - d)! : ℝ) * ∏ s : ZMod m, ((2 * (B s - blockCount S z s))! : ℝ))
            * (((2 * (n - e))! : ℝ)
                * ∏ s : ZMod m, ((B s - blockCount (S.reindex σ hσ) z s)! : ℝ))
          ≤ ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e)) : ℕ) : ℝ)
            * ((((n - e)! : ℝ)
                  * ∏ s : ZMod m, ((2 * (B s - blockCount (S.reindex σ hσ) z s))! : ℝ))
                * (((2 * (n - d))! : ℝ)
                    * ∏ s : ZMod m, ((B s - blockCount S z s)! : ℝ))) := by
        exact_mod_cast hcross
      have hKK' : ((specMaps S).card : ℝ) ≤ ((specMaps (S.reindex σ hσ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (specMaps_subset_reindex S σ hσ)
      have hfacP : ∀ N : ℕ, (0:ℝ) < (N ! : ℝ) := fun N => by exact_mod_cast N.factorial_pos
      have hprodP : ∀ C : ZMod m → ℕ, (0:ℝ) < ∏ s : ZMod m, ((C s)! : ℝ) :=
        fun C => Finset.prod_pos fun s _ => hfacP (C s)
      have hm0 : (0:ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      rw [pullbackDistSpec_eq_specCount, pullbackDistSpec_eq_specCount, card_longCodePoint,
        Nat.cast_pow]
      exact div_le_div_of_cross_pair
        (mul_pos (hfacP _) (hprodP fun s => B s - blockCount S z s))
        (mul_pos (hfacP _) (hprodP fun s => B s - blockCount (S.reindex σ hσ) z s))
        (pow_pos hm0 n) hCnn (Nat.cast_nonneg _) hKK'
        (le_of_lt (mul_pos (hfacP _)
          (hprodP fun s => 2 * (B s - blockCount (S.reindex σ hσ) z s))))
        hspecR hspecR' hcrossR
    · -- some conditioned pair of `S` is bichromatic: `μ_cond(S)` vanishes
      push Not at hz
      obtain ⟨k, hk⟩ := hz
      rw [pullbackDistSpec_eq_zero_of_specCount m S (specCount_eq_zero_of_ne m S hk)]
      exact mul_nonneg hCnn hnn
  · -- some multiplicity is odd: `μ_cond(S)` vanishes
    push Not at heven
    obtain ⟨s, hs⟩ := heven
    have h0 : specCount m S z = 0 :=
      Nat.le_zero.1 ((specCount_le_pullbackCount m S z).trans
        (le_of_eq (pullbackCount_eq_zero_of_odd z s hs)))
    rw [pullbackDistSpec_eq_zero_of_specCount m S h0]
    exact mul_nonneg hCnn hnn

/-- The crude spec-to-spec bound, valid for **every** `n`: `μ_cond(S) ≤ |S_{2n,n}| · μ_cond(S')`
for a sub-specification `S'`.  It absorbs the finitely many `n < 40md` left over by
`pullbackDistSpec_le_reindex_of_typical`. -/
theorem pullbackDistSpec_le_card_mul_reindex (m : ℕ) [NeZero m] {n d e : ℕ}
    (S : PairingSpec n d) (σ : Fin e → Fin d) (hσ : Function.Injective σ)
    (z : LongCodePoint m (2 * n)) :
    pullbackDistSpec m S z
      ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * pullbackDistSpec m (S.reindex σ hσ) z := by
  classical
  rw [pullbackDistSpec_eq_specCount, pullbackDistSpec_eq_specCount]
  have hM : (0:ℝ) < (Fintype.card (LongCodePoint m n) : ℝ) := by
    have : 0 < Fintype.card (LongCodePoint m n) := Fintype.card_pos
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (specMaps S).card with hK | hK
  · rw [hK]
    simp only [Nat.cast_zero, zero_mul, div_zero]
    positivity
  · have hKK : (specMaps S).card ≤ (specMaps (S.reindex σ hσ)).card :=
      Finset.card_le_card (specMaps_subset_reindex S σ hσ)
    have hK' : 0 < (specMaps (S.reindex σ hσ)).card := lt_of_lt_of_le hK hKK
    have hcount : (specCount m S z : ℝ) ≤ (specCount m (S.reindex σ hσ) z : ℝ) := by
      exact_mod_cast specCount_le_reindex m S σ hσ z
    have hcard : ((specMaps (S.reindex σ hσ)).card : ℝ)
        ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have hKR : (1:ℝ) ≤ ((specMaps S).card : ℝ) := by exact_mod_cast hK
    have hK'R : (0:ℝ) < ((specMaps (S.reindex σ hσ)).card : ℝ) := by exact_mod_cast hK'
    have hnn : (0:ℝ) ≤ (specCount m (S.reindex σ hσ) z : ℝ) := Nat.cast_nonneg _
    have hcardnn : (0:ℝ) ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) :=
      Nat.cast_nonneg _
    have hKcard : ((specMaps (S.reindex σ hσ)).card : ℝ)
        ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * ((specMaps S).card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hKR hcardnn]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (specCount m S z : ℝ)
          * (((specMaps (S.reindex σ hσ)).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ))
        ≤ (specCount m (S.reindex σ hσ) z : ℝ)
          * (((specMaps (S.reindex σ hσ)).card : ℝ)
              * (Fintype.card (LongCodePoint m n) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ ≤ (specCount m (S.reindex σ hσ) z : ℝ)
          * (((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * ((specMaps S).card : ℝ))
              * (Fintype.card (LongCodePoint m n) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKcard hM.le) hnn
      _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
          * (specCount m (S.reindex σ hσ) z : ℝ)
          * (((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) := by ring

/-- **`TR19-141` Lemma 4.7, spec-to-spec**, with the constant bound *outside* `n` — so
uniform in `n`, as Lemma 4.8 needs.  Its specialization to `S.single k` is what Lemma 4.8
uses (`pullbackDistSpec_le_single`). -/
theorem pullbackDistSpec_le_reindex (m : ℕ) [NeZero m] (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n e : ℕ) (S : PairingSpec n d) (σ : Fin e → Fin d)
      (hσ : Function.Injective σ) (z : LongCodePoint m (2 * n)),
      (∀ s : ZMod m, 2 * n ≤ 20 * m * symbolCount z s) →
      pullbackDistSpec m S z ≤ C * pullbackDistSpec m (S.reindex σ hσ) z := by
  classical
  have hm1 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) : ℕ) : ℝ)
    + (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ), ?_, ?_⟩
  · have hb : 0 < 40 * m := by omega
    have h1 : 0 < 2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) d) (pow_pos hb (2 * d)))
        (Nat.mul_pos (pow_pos hb d) (pow_pos (by norm_num) (2 * d)))
    have h1R : (0:ℝ) < ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2R : (0:ℝ) ≤ (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  intro n e S σ hσ z htyp
  have hed : e ≤ d := by simpa using Fintype.card_le_of_injective σ hσ
  have hnn : 0 ≤ pullbackDistSpec m (S.reindex σ hσ) z := pullbackDistSpec_nonneg m _ z
  by_cases hn : 40 * m * d ≤ n
  · have h := pullbackDistSpec_le_reindex_of_typical m S σ hσ z htyp hn
    have hmono : ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e)) : ℕ) : ℝ)
        ≤ ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) : ℕ) : ℝ) := by
      have hb : 1 ≤ 40 * m := by omega
      have : 2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ e * 2 ^ (2 * e))
          ≤ 2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hb hed)
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hed)))
      exact_mod_cast this
    have h2R : (0:ℝ) ≤ (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hn
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hd, Nat.mul_zero] at hn; omega
      · exact hd
    have hbase : 1 ≤ 40 * m * d := Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) hd1
    have hnle : n ≤ 40 * m * d := le_of_lt hn
    have hexp : 2 * n ≤ 80 * m * d :=
      calc 2 * n ≤ 2 * (40 * m * d) := Nat.mul_le_mul_left 2 hnle
        _ = 80 * m * d := by ring
    have hcard : Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) ≤ (40 * m * d) ^ (80 * m * d) := by
      refine (card_twoToOne_le n).trans ?_
      exact (Nat.pow_le_pow_left hnle (2 * n)).trans (Nat.pow_le_pow_right hbase hexp)
    have hcardR : (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        ≤ (((40 * m * d) ^ (80 * m * d) : ℕ) : ℝ) := by exact_mod_cast hcard
    have h := pullbackDistSpec_le_card_mul_reindex m S σ hσ z
    have h1R : (0:ℝ) ≤ ((2 ^ d * (40 * m) ^ (2 * d) * ((40 * m) ^ d * 2 ^ (2 * d)) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith

/-- **`TR19-141` Lemma 4.7 in the form Lemma 4.8 uses**: the conditional pull-back law of a
specification against that of the sub-specification carrying only its `k`-th (pre-defined) pair,
on a typical point, with a constant uniform in `n`. -/
theorem pullbackDistSpec_le_single (m : ℕ) [NeZero m] (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : PairingSpec n d) (k : Fin d)
      (z : LongCodePoint m (2 * n)),
      (∀ s : ZMod m, 2 * n ≤ 20 * m * symbolCount z s) →
      pullbackDistSpec m S z ≤ C * pullbackDistSpec m (S.single k) z := by
  obtain ⟨C, hC, h⟩ := pullbackDistSpec_le_reindex m d
  exact ⟨C, hC, fun n S k z htyp => h n 1 S _ _ z htyp⟩

/-! ### The product-alphabet reindex in Lemma 4.8

The two independent source points `(x₁, x₂)` in the squared influence are one source point over
the product alphabet.  The product alphabet is only identified with `ZMod (m * m)` as a finite
type; no ring structure is transported.  This is the exact reindex needed before applying the
conditional pull-back comparison at alphabet size `m * m`. -/

/-- A finite-type identification of the product alphabet with `ZMod (m * m)`. -/
def pairAlphabetEquiv (m : ℕ) [NeZero m] : ZMod m × ZMod m ≃ ZMod (m * m) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod])

/-- Apply a product-alphabet equivalence pointwise to two long-code points. -/
def pairPointEquiv {m N : ℕ} [NeZero m]
    (e : ZMod m × ZMod m ≃ ZMod (m * m)) :
    (LongCodePoint m N × LongCodePoint m N) ≃ LongCodePoint (m * m) N where
  toFun p := fun i => e (p.1 i, p.2 i)
  invFun z := (fun i => (e.symm (z i)).1, fun i => (e.symm (z i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv z := by
    funext i
    simp

@[simp] theorem pairPointEquiv_pullback {m n : ℕ} [NeZero m]
    (e : ZMod m × ZMod m ≃ ZMod (m * m))
    (π : TwoToOne (Fin (2 * n)) (Fin n))
    (x₁ x₂ : LongCodePoint m n) :
    pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)
      = pullback π.1 (pairPointEquiv e (x₁, x₂)) := by
  rfl

/-- The exact finite-sum reindex from two source points to one product-alphabet source point,
used in the proof of Lemma 4.8 (`avgSq_influence_restrict_spec_le`). -/
theorem sum_pairPullback_reindex {m n : ℕ} [NeZero m]
    (e : ZMod m × ZMod m ≃ ZMod (m * m))
    (π : TwoToOne (Fin (2 * n)) (Fin n))
    (F : LongCodePoint (m * m) (2 * n) → ℝ) :
    (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
        F (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)))
      = ∑ x : LongCodePoint (m * m) n, F (pullback π.1 x) := by
  let f : LongCodePoint m n × LongCodePoint m n → ℝ := fun p =>
    F (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))
  have hprod : (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n, f (x₁, x₂))
      = ∑ p : LongCodePoint m n × LongCodePoint m n, f p :=
    (Fintype.sum_prod_type f).symm
  change (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n, f (x₁, x₂))
      = _
  rw [hprod]
  exact Fintype.sum_equiv (pairPointEquiv e) _ _ fun p => by
    change F (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))
      = F (pullback π.1 (pairPointEquiv e p))
    rw [pairPointEquiv_pullback]

-- Lemma 4.8 is stated on the pre-conditioned space (`ERRATA.md` E20).  Fixing the pair
-- `S.single 0` makes the shift direction for the influence at `S.tgt 0` independent of the
-- sampled map, so the same influence functional is averaged over `specMaps S` and
-- `specMaps (S.single 0)`.  The typical part is compared by `pullbackDistSpec_le_single`, the
-- spec-to-spec form of Lemma 4.7; the unconditional law cannot serve as an intermediate, since it
-- does not see the prescribed equality on the fixed pair.
--
-- Squaring the influence uses two points, encoded by the type equivalence
-- `ZMod m × ZMod m ≃ ZMod (m * m)`; no ring equivalence is required.  For the atypical part, a
-- fixed symbol count has a constant-fraction deviation with probability `O(m²/n)` by Chebyshev,
-- and the union over the `m²` pair symbols still gives `O_m(1/n)`, which is the vanishing error
-- in the theorem.
/-- **`TR19-141` Lemma 4.8.**  Let `g` be supported on the `K`-roughly balanced points and let
`S` be a pairing specification with `d+1` pairs.  Writing `j = S.tgt 0` for the target of its
`0`-th pair — the paper's *pre-defined* pair `π(2n-1) = π(2n) = n` — the second moment of
`G[π] = I_j[g|_π]` over the maps realizing all of `S` is at most a constant times its second
moment over the maps realizing only the pre-defined pair, plus a term that vanishes as `n → ∞`.

Both sides live on the **pre-conditioned** space, which is what makes `G` the same random
variable on both and makes the paper's chain (3) legitimate; the paper's `A` is the remaining
`d` pairs `S.fst k, S.snd k` for `k ≠ 0`.  See the note above and `ERRATA.md` E20.

The statement is vacuous for `n < d+1` — there is then no `PairingSpec n (d+1)` at all, since its
`d+1` targets are distinct elements of `[n]` (`PairingSpec.le_of_pairingSpec`) — which is the
paper's standing "`d` small" and costs nothing, `d` being a constant. -/
theorem avgSq_influence_restrict_spec_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K)
    (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (n : ℕ) (S : PairingSpec n (d + 1)) (g : LongCodeRealFunc m (2 * n)),
        (∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0) →
        (∑ π ∈ specMaps S, longCodeInfluence (restrict g π) (S.tgt 0) ^ 2)
            / ((specMaps S).card : ℝ)
          ≤ C * ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2)
            / ((specMaps (S.single 0)).card : ℝ))
            + C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4) := by
  classical
  obtain ⟨Cpull, hCpull, hpull⟩ := pullbackDistSpec_le_single (m * m) (d + 1)
  obtain ⟨Csingle, hCsingle, hsingle⟩ := pullbackDistSpec_le_single m (d + 1)
  obtain ⟨Ccond, hCcond, hcond⟩ := expectation_pullbackDistCond_le m K hK
  let a : ℝ := K * Real.log (m : ℝ)
  let Nsmall : ℕ := Nat.ceil ((m : ℝ) * (2 + 4 / a + 16 * a))
  let Csmall : ℝ := 4 * (m : ℝ) ^ (2 * Nsmall) * ((Nsmall : ℝ) + 1)
  let Clarge : ℝ := 12800 * Csingle * Ccond * (m : ℝ) ^ 7
  refine ⟨Cpull + 1, Csmall + Clarge + 1, by positivity, by positivity, ?_⟩
  intro n S g hsupp
  let e : ZMod m × ZMod m ≃ ZMod (m * m) := pairAlphabetEquiv m
  let H : LongCodePoint (m * m) (2 * n) → ℝ := fun z =>
    sqDiffPair g (S.fst 0) (S.snd 0) ((pairPointEquiv e).symm z).1
      * sqDiffPair g (S.fst 0) (S.snd 0) ((pairPointEquiv e).symm z).2
  have hH_pair (z₁ z₂ : LongCodePoint m (2 * n)) :
      H (pairPointEquiv e (z₁, z₂))
        = sqDiffPair g (S.fst 0) (S.snd 0) z₁
          * sqDiffPair g (S.fst 0) (S.snd 0) z₂ := by
    simp [H]
  have hpair (π : TwoToOne (Fin (2 * n)) (Fin n)) :
      (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
        sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁)
          * sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₂))
        = ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    simpa only [hH_pair] using sum_pairPullback_reindex e π H
  have hsquare (π : TwoToOne (Fin (2 * n)) (Fin n)) (hπ : π ∈ specMaps S) :
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
          * longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
        = ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    have hπ' := mem_specMaps_iff.1 hπ 0
    have hInf := influence_restrict_eq g π (S.fst_ne_snd 0 0) hπ'.1 hπ'.2
    calc
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
          * longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
          = (∑ x : LongCodePoint m n,
              sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x))
            * ∑ x : LongCodePoint m n,
              sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x) := by
              calc
                _ = (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
                      * longCodeInfluence (restrict g π) (S.tgt 0))
                    * (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
                      * longCodeInfluence (restrict g π) (S.tgt 0)) := by ring
                _ = _ := by rw [hInf]
      _ = ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
            sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁)
              * sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₂) :=
        Fintype.sum_mul_sum _ _
      _ = ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := hpair π
  have hsquareSingle (π : TwoToOne (Fin (2 * n)) (Fin n))
      (hπ : π ∈ specMaps (S.single 0)) :
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
          * longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
        = ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    have hπ' := mem_specMaps_iff.1 hπ 0
    have hπ0 : π.1 (S.fst 0) = S.tgt 0 ∧ π.1 (S.snd 0) = S.tgt 0 := by
      simpa using hπ'
    have hInf := influence_restrict_eq g π (S.fst_ne_snd 0 0) hπ0.1 hπ0.2
    calc
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
          * longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
          = (∑ x : LongCodePoint m n,
              sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x))
            * ∑ x : LongCodePoint m n,
              sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x) := by
              calc
                _ = (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
                      * longCodeInfluence (restrict g π) (S.tgt 0))
                    * (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
                      * longCodeInfluence (restrict g π) (S.tgt 0)) := by ring
                _ = _ := by rw [hInf]
      _ = ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
            sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁)
              * sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₂) :=
        Fintype.sum_mul_sum _ _
      _ = ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := hpair π
  have hsumSquare :
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
          * (∑ π ∈ specMaps S, longCodeInfluence (restrict g π) (S.tgt 0) ^ 2)
        = ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun π hπ => hsquare π hπ
  have hsumSpec := sum_specCount_mul (m := m * m) S H
  have hdist (T : PairingSpec n (d + 1)) (hT : 0 < (specMaps T).card) :
      (∑ z : LongCodePoint (m * m) (2 * n),
          pullbackDistSpec (m * m) T z * H z)
          * ((specMaps T).card : ℝ) * (m * m : ℝ) ^ n
        = ∑ π ∈ specMaps T, ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    have hSpecT := sum_specCount_mul (m := m * m) T H
    have hcard : (Fintype.card (LongCodePoint (m * m) n) : ℝ) = (m * m : ℝ) ^ n := by
      rw [card_longCodePoint]
      push_cast
      rfl
    have hT0 : ((specMaps T).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hT)
    rw [← hSpecT]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pullbackDistSpec_eq_specCount, hcard]
    field_simp
  have hsymbol (π : TwoToOne (Fin (2 * n)) (Fin n))
      (x₁ x₂ : LongCodePoint m n) (a b : ZMod m) :
      symbolCount (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) (e (a, b))
        = 2 * countOn (univ.filter fun k : Fin n => x₁ k = a) x₂ b := by
    rw [pairPointEquiv_pullback, symbolCount_pullback]
    have hset : (univ.filter fun k : Fin n => (pairPointEquiv e (x₁, x₂)) k = e (a, b))
        = (univ.filter fun k : Fin n => x₁ k = a).filter fun k => x₂ k = b := by
      ext k
      simp [pairPointEquiv, e.injective.eq_iff]
    rw [symbolCount, hset]
    rfl
  have hnpos : 0 < n := by
    have hdn := S.le_of_pairingSpec
    omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let productTypical : LongCodePoint (m * m) (2 * n) → Prop := fun z =>
    ∀ s : ZMod (m * m), 2 * n ≤ 20 * (m * m) * symbolCount z s
  have hbadFiber (π : TwoToOne (Fin (2 * n)) (Fin n))
      (x₁ : LongCodePoint m n)
      (h₁ : sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁) ≠ 0)
      (hlarge : 4 ≤ K * Real.log m * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log m * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2) :
      (((univ.filter fun x₂ : LongCodePoint m n =>
        ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂))).card : ℝ))
        ≤ 1600 * (m : ℝ) ^ 7 / (n : ℝ) * (m : ℝ) ^ n := by
    have hnear : IsNearlyRoughlyBalanced m n K (pullback π.1 x₁) := by
      by_contra hnot
      exact h₁ (sqDiffPair_eq_zero_of_not_nearlyBalanced g hsupp
        (S.fst 0) (S.snd 0) hnot)
    have hfour := isRoughlyBalanced_four_of_nearly hnear hlarge.1
    have hTlower (a : ZMod m) :
        (n : ℝ) / (2 * m) ≤
          ((univ.filter fun k : Fin n => x₁ k = a).card : ℝ) := by
      have hsc := symbolCount_ge_of_isRoughlyBalanced hK hfour
        hlarge.2.1 hlarge.2.2 a
      rw [symbolCount_pullback] at hsc
      push_cast at hsc
      change (n : ℝ) / m + 1 ≤
        2 * ((univ.filter fun k : Fin n => x₁ k = a).card : ℝ) at hsc
      by_contra hbad
      push Not at hbad
      field_simp at hbad hsc
      nlinarith
    let t : ℝ := (n : ℝ) / (40 * (m : ℝ) * (m : ℝ))
    have ht : 0 < t := by
      dsimp [t]
      positivity
    have hbad_subset :
        (univ.filter fun x₂ : LongCodePoint m n =>
          ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)))
          ⊆ univ.biUnion (fun p : ZMod m × ZMod m =>
            univ.filter fun x₂ : LongCodePoint m n =>
              t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
                - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|) := by
      intro x₂ hx
      have hbad := (Finset.mem_filter.1 hx).2
      dsimp [productTypical] at hbad
      push Not at hbad
      obtain ⟨s, hs⟩ := hbad
      obtain ⟨p, hp⟩ := e.surjective s
      have hs' : ¬ 2 * n ≤
          20 * (m * m) *
            symbolCount (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) (e p) := by
        simpa [hp] using hs
      have hsNat : 20 * (m * m) *
          symbolCount (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) (e p) < 2 * n :=
        Nat.lt_of_not_ge hs'
      rw [hsymbol π x₁ x₂ p.1 p.2] at hsNat
      have hsR : (20 : ℝ) * ((m * m : ℕ) : ℝ)
          * ((2 * countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℕ) : ℝ)
            < (2 * n : ℕ) := by
        exact_mod_cast hsNat
      push_cast at hsR
      have hcountlt :
          (countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
            < (n : ℝ) / (20 * (m : ℝ) * (m : ℝ)) := by
        apply (lt_div_iff₀ (by positivity)).2
        nlinarith [hsR]
      have hmean :
          (n : ℝ) / (2 * (m : ℝ) * (m : ℝ)) ≤
            ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m := by
        have hdiv := div_le_div_of_nonneg_right (hTlower p.1) (by positivity : (0 : ℝ) ≤ m)
        calc
          (n : ℝ) / (2 * (m : ℝ) * (m : ℝ))
              = ((n : ℝ) / (2 * (m : ℝ))) / m := by field_simp
          _ ≤ ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m := hdiv
      have hconst :
          t + (n : ℝ) / (20 * (m : ℝ) * (m : ℝ))
            ≤ (n : ℝ) / (2 * (m : ℝ) * (m : ℝ)) := by
        dsimp [t]
        field_simp
        nlinarith [show (0 : ℝ) < n by exact_mod_cast hnpos]
      have hdev : t <
          ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m
            - (countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ) := by
        nlinarith [hmean, hcountlt, hconst]
      have hnonpos :
          (countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
            - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m ≤ 0 := by
        linarith
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [abs_of_nonpos hnonpos]
      linarith [hdev]
    have hcardFar (p : ZMod m × ZMod m) :
        ((univ.filter fun x₂ : LongCodePoint m n =>
          t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
            - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|).card : ℝ)
          ≤ 1600 * (m : ℝ) ^ 5 / (n : ℝ) * (m : ℝ) ^ n := by
      let T : Finset (Fin n) := univ.filter fun k => x₁ k = p.1
      have hTupper : (T.card : ℝ) ≤ n := by
        have hnat : T.card ≤ n := by
          dsimp [T]
          have hcard :
              (univ.filter fun k : Fin n => x₁ k = p.1).card
                ≤ (univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          simpa using hcard
        exact_mod_cast hnat
      have hfar := card_countOn_far_le T p.2 ht
      have hfar' :
          ((univ.filter fun x₂ : LongCodePoint m n =>
            t < |(countOn T x₂ p.2 : ℝ) - (T.card : ℝ) / m|).card : ℝ)
            ≤ (m : ℝ) ^ n * (((T.card : ℝ) * ((m : ℝ) - 1))
              / ((m : ℝ) * m)) / t ^ 2 := by
        exact (le_div_iff₀ (sq_pos_of_pos ht)).2 hfar
      have hmone : (m : ℝ) - 1 ≤ m := by linarith
      dsimp [T] at hfar' ⊢
      dsimp [T] at hTupper
      have hMone : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
      have hprod :
          ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) * ((m : ℝ) - 1)
            ≤ (n : ℝ) * (m : ℝ) ^ 3 := by
        have h1 :
            ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) * ((m : ℝ) - 1)
              ≤ (n : ℝ) * (m : ℝ) :=
          mul_le_mul hTupper hmone (by positivity) (by positivity)
        have h2 : (n : ℝ) * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 3 := by
          have hmPow : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
            nlinarith [sq_nonneg ((m : ℝ) - 1)]
          exact mul_le_mul_of_nonneg_left hmPow (by positivity)
        exact h1.trans h2
      calc
        ((univ.filter fun x₂ : LongCodePoint m n =>
            t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
              - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|).card : ℝ)
            ≤ (m : ℝ) ^ n * (((((univ.filter fun k : Fin n => x₁ k = p.1).card : ℕ) : ℝ)
              * ((m : ℝ) - 1)) / ((m : ℝ) * m)) / t ^ 2 := hfar'
        _ ≤ 1600 * (m : ℝ) ^ 5 / (n : ℝ) * (m : ℝ) ^ n := by
          dsimp [t]
          field_simp
          nlinarith [hprod]
    have hcardNat := Finset.card_le_card hbad_subset
    have hbiUnion := Finset.card_biUnion_le
      (s := (univ : Finset (ZMod m × ZMod m)))
      (t := fun p : ZMod m × ZMod m =>
        univ.filter fun x₂ : LongCodePoint m n =>
          t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
            - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|)
    have hcardR :
        ((univ.filter fun x₂ : LongCodePoint m n =>
          ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂))).card : ℝ)
          ≤ ∑ p : ZMod m × ZMod m,
            ((univ.filter fun x₂ : LongCodePoint m n =>
              t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
                - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|).card : ℝ) := by
      exact_mod_cast hcardNat.trans hbiUnion
    calc
      ((univ.filter fun x₂ : LongCodePoint m n =>
        ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂))).card : ℝ)
          ≤ ∑ p : ZMod m × ZMod m,
            ((univ.filter fun x₂ : LongCodePoint m n =>
              t < |(countOn (univ.filter fun k : Fin n => x₁ k = p.1) x₂ p.2 : ℝ)
                - ((univ.filter fun k : Fin n => x₁ k = p.1).card : ℝ) / m|).card : ℝ) := hcardR
      _ ≤ ∑ _p : ZMod m × ZMod m,
          (1600 * (m : ℝ) ^ 5 / (n : ℝ) * (m : ℝ) ^ n) := by
        exact Finset.sum_le_sum fun p _ => hcardFar p
      _ = 1600 * (m : ℝ) ^ 7 / (n : ℝ) * (m : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
          nsmul_eq_mul]
        push_cast
        ring
  have htyp_swap (z₁ z₂ : LongCodePoint m (2 * n)) :
      productTypical (pairPointEquiv e (z₁, z₂)) ↔
        productTypical (pairPointEquiv e (z₂, z₁)) := by
    constructor
    · intro h z
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective z
      have hsc :
          symbolCount (pairPointEquiv e (z₂, z₁)) (e (a, b)) =
            symbolCount (pairPointEquiv e (z₁, z₂)) (e (b, a)) := by
        rw [symbolCount, symbolCount]
        congr 1
        ext k
        simp [pairPointEquiv, e.injective.eq_iff, and_comm]
      rw [hsc]
      exact h (e (b, a))
    · intro h z
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective z
      have hsc :
          symbolCount (pairPointEquiv e (z₁, z₂)) (e (a, b)) =
            symbolCount (pairPointEquiv e (z₂, z₁)) (e (b, a)) := by
        rw [symbolCount, symbolCount]
        congr 1
        ext k
        simp [pairPointEquiv, e.injective.eq_iff, and_comm]
      rw [hsc]
      exact h (e (b, a))
  let Hbad : LongCodePoint (m * m) (2 * n) → ℝ := fun z =>
    if ¬ productTypical z then H z else 0
  have hHbad_pair (z₁ z₂ : LongCodePoint m (2 * n)) :
      Hbad (pairPointEquiv e (z₁, z₂)) =
        if ¬ productTypical (pairPointEquiv e (z₁, z₂)) then
          sqDiffPair g (S.fst 0) (S.snd 0) z₁
            * sqDiffPair g (S.fst 0) (S.snd 0) z₂
        else 0 := by
    simp [Hbad, hH_pair]
  have hpairBad (π : TwoToOne (Fin (2 * n)) (Fin n)) :
      (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
        if ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) then
          sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁)
            * sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₂)
        else 0)
        = ∑ x : LongCodePoint (m * m) n, Hbad (pullback π.1 x) := by
    simpa only [hHbad_pair] using sum_pairPullback_reindex e π Hbad
  have hA1eq (π : TwoToOne (Fin (2 * n)) (Fin n)) :
      (∑ p ∈ (univ.filter fun p : LongCodePoint m n × LongCodePoint m n =>
          ¬ productTypical (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))),
          (sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 p.1)) ^ 2)
        = ∑ x₁ : LongCodePoint m n,
            (sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁)) ^ 2 *
              ((univ.filter fun x₂ : LongCodePoint m n =>
                ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂))).card : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_filter]
    simp only
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hA2eq (π : TwoToOne (Fin (2 * n)) (Fin n)) :
      (∑ p ∈ (univ.filter fun p : LongCodePoint m n × LongCodePoint m n =>
          ¬ productTypical (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))),
          (sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 p.2)) ^ 2)
        = ∑ p ∈ (univ.filter fun p : LongCodePoint m n × LongCodePoint m n =>
          ¬ productTypical (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))),
          (sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 p.1)) ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv (Equiv.prodComm (LongCodePoint m n) (LongCodePoint m n)) _ _
      (fun p => by
        by_cases hbad : ¬ productTypical
            (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))
        · have hbad' : ¬ productTypical
              (pairPointEquiv e (pullback π.1 p.2, pullback π.1 p.1)) := by
            intro hgood
            exact hbad ((htyp_swap (pullback π.1 p.1) (pullback π.1 p.2)).2 hgood)
          have hbad₀ : ¬ productTypical
              (pullback π.1 (pairPointEquiv e p)) := by
            intro hgood
            apply hbad
            rw [pairPointEquiv_pullback]
            simpa only [Prod.eta] using hgood
          have hbad₀' : ¬ productTypical
              (pullback π.1 (pairPointEquiv e (p.2, p.1))) := by
            intro hgood
            apply hbad'
            rw [pairPointEquiv_pullback]
            exact hgood
          simp [hbad₀, hbad₀', Equiv.prodComm]
        · have hgood : productTypical
              (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2)) := by
            exact not_not.mp hbad
          have hgood' : productTypical
              (pairPointEquiv e (pullback π.1 p.2, pullback π.1 p.1)) :=
            (htyp_swap (pullback π.1 p.1) (pullback π.1 p.2)).1 hgood
          have hgood₀ : productTypical
              (pullback π.1 (pairPointEquiv e p)) := by
            rw [← pairPointEquiv_pullback]
            simpa only [Prod.eta] using hgood
          have hgood₀' : productTypical
              (pullback π.1 (pairPointEquiv e (p.2, p.1))) := by
            rw [← pairPointEquiv_pullback]
            exact hgood'
          simp [hgood₀, hgood₀', Equiv.prodComm])
  let U : LongCodePoint m (2 * n) → ℝ := fun x =>
    sqDiffPair g (S.fst 0) (S.snd 0) x
  let Mbad : ℝ := 1600 * (m : ℝ) ^ 7 / (n : ℝ) * (m : ℝ) ^ n
  let B : (TwoToOne (Fin (2 * n)) (Fin n)) →
      Finset (LongCodePoint m n × LongCodePoint m n) := fun π =>
    univ.filter fun p : LongCodePoint m n × LongCodePoint m n =>
      ¬ productTypical (pairPointEquiv e (pullback π.1 p.1, pullback π.1 p.2))
  have hbadPerMap (π : TwoToOne (Fin (2 * n)) (Fin n))
      (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2) :
      (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
        if ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) then
          U (pullback π.1 x₁) * U (pullback π.1 x₂)
        else 0)
        ≤ ∑ x₁ : LongCodePoint m n, U (pullback π.1 x₁) ^ 2 * Mbad := by
    have hsum :
        (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
          if ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) then
            U (pullback π.1 x₁) * U (pullback π.1 x₂)
          else 0)
          = ∑ p ∈ B π, U (pullback π.1 p.1) * U (pullback π.1 p.2) := by
      simp only [B, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    have hA1 :
        (∑ p ∈ B π, U (pullback π.1 p.1) ^ 2) =
          ∑ x₁ : LongCodePoint m n, U (pullback π.1 x₁) ^ 2 *
            ((univ.filter fun x₂ : LongCodePoint m n =>
              ¬ productTypical
                (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂))).card : ℝ) := by
      simpa [B, U] using hA1eq π
    have hA2 :
        (∑ p ∈ B π, U (pullback π.1 p.2) ^ 2) =
          ∑ p ∈ B π, U (pullback π.1 p.1) ^ 2 := by
      simpa [B, U] using hA2eq π
    have hA1bound :
        (∑ p ∈ B π, U (pullback π.1 p.1) ^ 2) ≤
          ∑ x₁ : LongCodePoint m n, U (pullback π.1 x₁) ^ 2 * Mbad := by
      rw [hA1]
      apply Finset.sum_le_sum
      intro x₁ hx₁
      by_cases hu : U (pullback π.1 x₁) = 0
      · simp [hu]
      · have hcount := hbadFiber π x₁ (by simpa [U] using hu) hlarge
        have hterm := mul_le_mul_of_nonneg_left hcount
          (sq_nonneg (U (pullback π.1 x₁)))
        simpa [Mbad] using hterm
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (B π)
      (fun p => U (pullback π.1 p.1)) (fun p => U (pullback π.1 p.2))
    have hA1nonneg : 0 ≤ ∑ p ∈ B π, U (pullback π.1 p.1) ^ 2 :=
      Finset.sum_nonneg fun p hp => sq_nonneg _
    calc
      (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
          if ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) then
            U (pullback π.1 x₁) * U (pullback π.1 x₂)
          else 0) =
          ∑ p ∈ B π, U (pullback π.1 p.1) * U (pullback π.1 p.2) := hsum
      _ ≤ √(∑ p ∈ B π, U (pullback π.1 p.1) ^ 2) *
          √(∑ p ∈ B π, U (pullback π.1 p.2) ^ 2) := hcs
      _ = ∑ p ∈ B π, U (pullback π.1 p.1) ^ 2 := by
        rw [hA2]
        exact Real.mul_self_sqrt hA1nonneg
      _ ≤ ∑ x₁ : LongCodePoint m n, U (pullback π.1 x₁) ^ 2 * Mbad := hA1bound
  have hbadSource (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
      2 ≤ (n : ℝ) / m ∧
      4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2) :
      (∑ π ∈ specMaps S, ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
        if ¬ productTypical (pairPointEquiv e (pullback π.1 x₁, pullback π.1 x₂)) then
          U (pullback π.1 x₁) * U (pullback π.1 x₂)
        else 0)
        ≤ ∑ π ∈ specMaps S, ∑ x₁ : LongCodePoint m n,
          U (pullback π.1 x₁) ^ 2 * Mbad := by
    apply Finset.sum_le_sum
    intro π hπ
    exact hbadPerMap π hlarge
  have hsingleDist (z : LongCodePoint m (2 * n)) :
      pullbackDistSpec m (S.single 0) z =
        pullbackDistCond m n (S.fst 0) (S.snd 0) (S.tgt 0) z := by
    classical
    have h1 :
        (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          p.1 ∈ specMaps (S.single 0) ∧ pullback p.1.1 p.2 = z) =
          univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
            (p.1.1 (S.fst 0) = S.tgt 0 ∧ p.1.1 (S.snd 0) = S.tgt 0) ∧
              pullback p.1.1 p.2 = z := by
      refine Finset.filter_congr fun p _ => ?_
      rw [specMaps_single]
      simp
    have hcard : specMaps (S.single 0) =
        condMaps n (S.fst 0) (S.snd 0) (S.tgt 0) := by
      rw [specMaps_single, condMaps]
    rw [pullbackDistSpec, pullbackDistCond, pullbackCondCount, h1, hcard]
  set_option maxHeartbeats 1000000 in
  have hUdist (hSpos : 0 < (specMaps S).card) :
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m S z * U z ^ 2)
          * ((specMaps S).card : ℝ) * (m : ℝ) ^ n
        = ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n, U (pullback π.1 x) ^ 2 := by
    have hSpecU := sum_specCount_mul (m := m) S (fun z => U z ^ 2)
    have hcard : (Fintype.card (LongCodePoint m n) : ℝ) = (m : ℝ) ^ n := by
      rw [card_longCodePoint]
      push_cast
      rfl
    have hS0 : ((specMaps S).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hSpos)
    rw [← hSpecU]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pullbackDistSpec_eq_specCount, hcard]
    have hpow : (m : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hS0, hpow]
  have hUmu (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
      2 ≤ (n : ℝ) / m ∧
      4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2) :
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m S z * U z ^ 2)
        ≤ Csingle * ∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m (S.single 0) z * U z ^ 2 := by
    calc
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m S z * U z ^ 2) ≤
          ∑ z : LongCodePoint m (2 * n),
            Csingle * (pullbackDistSpec m (S.single 0) z * U z ^ 2) := by
              refine Finset.sum_le_sum fun z hz => ?_
              by_cases hu : U z = 0
              · simp [hu]
              · have hnear : IsNearlyRoughlyBalanced m n K z := by
                  by_contra hnot
                  apply hu
                  have hzero := sqDiffPair_eq_zero_of_not_nearlyBalanced g hsupp
                    (S.fst 0) (S.snd 0) hnot
                  simpa [U] using hzero
                have hfour := isRoughlyBalanced_four_of_nearly hnear hlarge.1
                have htyp : ∀ a : ZMod m, 2 * n ≤ 20 * m * symbolCount z a := by
                  intro a
                  have hsc := symbolCount_ge_of_isRoughlyBalanced hK hfour
                    hlarge.2.1 hlarge.2.2 a
                  have hscR : (n : ℝ) / m + 1 ≤ (symbolCount z a : ℝ) := hsc
                  have hdiv : (n : ℝ) / m * m = n := by
                    exact div_mul_cancel₀ _ hm0.ne'
                  have htarget : (2 : ℝ) * n ≤ 20 * m * (symbolCount z a : ℝ) := by
                    nlinarith [hscR, hm0, hdiv]
                  exact_mod_cast htarget
                have hcomp := hsingle n S 0 z htyp
                have hmul := mul_le_mul_of_nonneg_right hcomp (sq_nonneg (U z))
                simpa [mul_assoc] using hmul
      _ = Csingle * ∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m (S.single 0) z * U z ^ 2 := by
            rw [← Finset.mul_sum]
  have hcondU :
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistCond m n (S.fst 0) (S.snd 0) (S.tgt 0) z * U z ^ 2)
        ≤ Ccond * ((∑ z : LongCodePoint m (2 * n), U z ^ 2) /
          (m : ℝ) ^ (2 * n)) := by
    exact hcond n (S.fst 0) (S.snd 0) (S.tgt 0) (S.fst_ne_snd 0 0)
      (fun z => U z ^ 2) (fun z => sq_nonneg _) (fun z hz => by
        have hzero := sqDiffPair_eq_zero_of_not_nearlyBalanced g hsupp
          (S.fst 0) (S.snd 0) hz
        simp [U, hzero])
  have hcondSingle :
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m (S.single 0) z * U z ^ 2)
        ≤ Ccond * ((∑ z : LongCodePoint m (2 * n), U z ^ 2) /
          (m : ℝ) ^ (2 * n)) := by
    calc
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m (S.single 0) z * U z ^ 2) =
          ∑ z : LongCodePoint m (2 * n),
            pullbackDistCond m n (S.fst 0) (S.snd 0) (S.tgt 0) z * U z ^ 2 := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [hsingleDist]
      _ ≤ Ccond * ((∑ z : LongCodePoint m (2 * n), U z ^ 2) /
          (m : ℝ) ^ (2 * n)) := hcondU
  set_option maxHeartbeats 1000000 in
  have hsourceU (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
      2 ≤ (n : ℝ) / m ∧
      4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2)
      (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint m n, U (pullback π.1 x) ^ 2)
        ≤ Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
          ((∑ z : LongCodePoint m (2 * n), U z ^ 2) / (m : ℝ) ^ (2 * n)) := by
    rw [← hUdist hSpos]
    calc
      (∑ z : LongCodePoint m (2 * n),
          pullbackDistSpec m S z * U z ^ 2) *
          ((specMaps S).card : ℝ) * (m : ℝ) ^ n
          ≤ (Csingle * ∑ z : LongCodePoint m (2 * n),
              pullbackDistSpec m (S.single 0) z * U z ^ 2) *
              ((specMaps S).card : ℝ) * (m : ℝ) ^ n := by
            have hcardnon : 0 ≤ ((specMaps S).card : ℝ) := Nat.cast_nonneg _
            have hpow : 0 ≤ (m : ℝ) ^ n := (pow_pos hm0 n).le
            have htmp := mul_le_mul_of_nonneg_right (hUmu hlarge) hcardnon
            have htmp' := mul_le_mul_of_nonneg_right htmp hpow
            convert htmp' using 1
      _ ≤ Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
          ((∑ z : LongCodePoint m (2 * n), U z ^ 2) / (m : ℝ) ^ (2 * n)) := by
            have hnon : 0 ≤ ((specMaps S).card : ℝ) * (m : ℝ) ^ n :=
              mul_nonneg (Nat.cast_nonneg _) (pow_pos hm0 n).le
            have hmul := mul_le_mul_of_nonneg_left hcondSingle hCsingle.le
            have hmul' := mul_le_mul_of_nonneg_right hmul hnon
            calc
              (Csingle * ∑ z : LongCodePoint m (2 * n),
                  pullbackDistSpec m (S.single 0) z * U z ^ 2) *
                  ((specMaps S).card : ℝ) * (m : ℝ) ^ n =
                (Csingle * ∑ z : LongCodePoint m (2 * n),
                  pullbackDistSpec m (S.single 0) z * U z ^ 2) *
                  (((specMaps S).card : ℝ) * (m : ℝ) ^ n) := by ring
              _ ≤ (Csingle * (Ccond *
                  ((∑ z : LongCodePoint m (2 * n), U z ^ 2) /
                    (m : ℝ) ^ (2 * n)))) *
                  (((specMaps S).card : ℝ) * (m : ℝ) ^ n) := hmul'
              _ = _ := by ring
  have hfourDiff (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have hsq : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (a + b)]
    have hmul := mul_self_le_mul_self (sq_nonneg (a - b)) hsq
    nlinarith [hmul, sq_nonneg (a ^ 2 - b ^ 2)]
  have hUglobal :
      (∑ z : LongCodePoint m (2 * n), U z ^ 2) ≤
        16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
    have hpoint (z : LongCodePoint m (2 * n)) :
        U z ^ 2 ≤ (m : ℝ) * ∑ s : ZMod m,
          (g z - g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s)) ^ 4 := by
      let d : ZMod m → ℝ := fun s =>
        (g z - g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s)) ^ 2
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (ZMod m))
        (fun _ : ZMod m => (1 : ℝ)) d
      have hcard : ((univ : Finset (ZMod m)).card : ℝ) = (m : ℝ) := by
        rw [Finset.card_univ, ZMod.card]
      have hcs' : (∑ s : ZMod m, d s) ≤
          Real.sqrt (m : ℝ) * Real.sqrt (∑ s : ZMod m, d s ^ 2) := by
        simpa [hcard] using hcs
      have hsum_nonneg : 0 ≤ ∑ s : ZMod m, d s :=
        Finset.sum_nonneg fun s hs => by dsimp [d]; positivity
      have hmul := mul_self_le_mul_self hsum_nonneg hcs'
      have hsqrtm : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsum4nonneg : 0 ≤ ∑ s : ZMod m, d s ^ 2 :=
        Finset.sum_nonneg fun s hs => sq_nonneg _
      have hsqrt4 : (Real.sqrt (∑ s : ZMod m, d s ^ 2)) ^ 2 =
          ∑ s : ZMod m, d s ^ 2 := Real.sq_sqrt hsum4nonneg
      have hsq : (∑ s : ZMod m, d s) ^ 2 ≤
          (m : ℝ) * ∑ s : ZMod m, d s ^ 2 := by
        have hsq' : (∑ s : ZMod m, d s) ^ 2 ≤
            (Real.sqrt (m : ℝ) * Real.sqrt (∑ s : ZMod m, d s ^ 2)) ^ 2 := by
          simpa only [pow_two] using hmul
        rw [mul_pow, hsqrtm, hsqrt4] at hsq'
        exact hsq'
      dsimp [d] at hsq
      change (sqDiffPair g (S.fst 0) (S.snd 0) z) ^ 2 ≤
        (m : ℝ) * ∑ s : ZMod m,
          (g z - g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s)) ^ 4
      rw [sqDiffPair]
      convert hsq using 1
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      ring
    have hdiff (z : LongCodePoint m (2 * n)) (s : ZMod m) :
        (g z - g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s)) ^ 4 ≤
          8 * (g z ^ 4 + g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) :=
      hfourDiff _ _
    have hshift (s : ZMod m) :
        (∑ z : LongCodePoint m (2 * n),
          g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) =
          ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
      exact Fintype.sum_equiv
        (Equiv.addRight (unitShift (S.fst 0) s + unitShift (S.snd 0) s)) _ _
        (fun z => by
          have hz :
              (Equiv.addRight (unitShift (S.fst 0) s + unitShift (S.snd 0) s)) z =
                z + (unitShift (S.fst 0) s + unitShift (S.snd 0) s) := rfl
          rw [hz, add_assoc])
    have hbaseSum :
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, g z ^ 4) =
          (m : ℝ) * ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
      rw [Finset.sum_comm]
      simp [Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hshiftSum :
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m,
          g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) =
          (m : ℝ) * ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun s _ => hshift s]
      simp [Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hconst (f : LongCodePoint m (2 * n) → ZMod m → ℝ) :
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, 8 * f z s) =
          8 * ∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, f z s := by
      calc
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, 8 * f z s) =
            ∑ z : LongCodePoint m (2 * n), 8 * ∑ s : ZMod m, f z s := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [← Finset.mul_sum]
        _ = 8 * ∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, f z s := by
          rw [← Finset.mul_sum]
    have hdecomp :
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m,
          8 * (g z ^ 4 +
            g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4)) =
          8 * (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, g z ^ 4) +
            8 * (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m,
              g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) := by
      calc
        (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m,
            8 * (g z ^ 4 +
              g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4)) =
            ∑ z : LongCodePoint m (2 * n),
              ∑ s : ZMod m, (8 * g z ^ 4 +
                8 * g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) := by
                apply Finset.sum_congr rfl
                intro z hz
                apply Finset.sum_congr rfl
                intro s hs
                rw [mul_add]
        _ = ∑ z : LongCodePoint m (2 * n),
              (∑ s : ZMod m, 8 * g z ^ 4 +
                ∑ s : ZMod m,
                  8 * g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) := by
                apply Finset.sum_congr rfl
                intro z hz
                rw [Finset.sum_add_distrib]
        _ = (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m, 8 * g z ^ 4) +
              (∑ z : LongCodePoint m (2 * n), ∑ s : ZMod m,
                8 * g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) := by
                rw [Finset.sum_add_distrib]
        _ = _ := by rw [hconst, hconst]
    calc
      ∑ z : LongCodePoint m (2 * n), U z ^ 2 ≤
          ∑ z : LongCodePoint m (2 * n),
            (m : ℝ) * ∑ s : ZMod m,
              (g z - g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s)) ^ 4 :=
        Finset.sum_le_sum fun z hz => hpoint z
      _ ≤ ∑ z : LongCodePoint m (2 * n),
            (m : ℝ) * ∑ s : ZMod m,
              8 * (g z ^ 4 +
                g (z + unitShift (S.fst 0) s + unitShift (S.snd 0) s) ^ 4) := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s hs => hdiff z s) (by positivity)
      _ = 16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
        rw [← Finset.mul_sum, hdecomp, hbaseSum, hshiftSum]
        ring
  have hsumSquareSingle :
      (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
          ∑ π ∈ specMaps (S.single 0),
            longCodeInfluence (restrict g π) (S.tgt 0) ^ 2 =
        ∑ π ∈ specMaps (S.single 0),
          ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun π hπ => hsquareSingle π hπ
  have hH_nonneg (z : LongCodePoint (m * m) (2 * n)) : 0 ≤ H z := by
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (pairPointEquiv e).surjective z
    rw [hH_pair]
    exact mul_nonneg
      (sqDiffPair_nonneg g (S.fst 0) (S.snd 0) z₁)
      (sqDiffPair_nonneg g (S.fst 0) (S.snd 0) z₂)
  have hUpoint (z : LongCodePoint m (2 * n)) :
      U z ^ 2 ≤ 16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4 := by
    calc
      U z ^ 2 ≤ ∑ w : LongCodePoint m (2 * n), U w ^ 2 :=
        Finset.single_le_sum (f := fun w => U w ^ 2)
          (fun w _ => sq_nonneg _) (Finset.mem_univ z)
      _ ≤ 16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4 := hUglobal
  have hUprod (z₁ z₂ : LongCodePoint m (2 * n)) :
      U z₁ * U z₂ ≤ 16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4 := by
    have h1 := hUpoint z₁
    have h2 := hUpoint z₂
    nlinarith [sq_nonneg (U z₁ - U z₂)]
  have hcrudeMap (π : TwoToOne (Fin (2 * n)) (Fin n)) :
      ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) ≤
        (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
          (16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4) := by
    rw [← hpair π]
    calc
      (∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
          sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₁) *
            sqDiffPair g (S.fst 0) (S.snd 0) (pullback π.1 x₂)) ≤
          ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
            16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4 := by
        refine Finset.sum_le_sum fun x₁ hx₁ => ?_
        refine Finset.sum_le_sum fun x₂ hx₂ => ?_
        simpa [U] using hUprod (pullback π.1 x₁) (pullback π.1 x₂)
      _ = (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
          (16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hcrudeSource :
      ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x) ≤
        ((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
          (16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4) := by
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)) ≤
          ∑ π ∈ specMaps S,
            (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
              (16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4) := by
        refine Finset.sum_le_sum fun π hπ => hcrudeMap π
      _ = ((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
          (16 * (m : ℝ) ^ 2 * ∑ w : LongCodePoint m (2 * n), g w ^ 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  let Htyp : LongCodePoint (m * m) (2 * n) → ℝ := fun z =>
    if productTypical z then H z else 0
  have hHtyp_nonneg (z : LongCodePoint (m * m) (2 * n)) : 0 ≤ Htyp z := by
    by_cases hz : productTypical z
    · simp [Htyp, hz, hH_nonneg z]
    · simp [Htyp, hz]
  have hHsplit (z : LongCodePoint (m * m) (2 * n)) :
      H z = Htyp z + Hbad z := by
    by_cases hz : productTypical z <;> simp [Htyp, Hbad, hz]
  have hsinglePos (hSpos : 0 < (specMaps S).card) :
      0 < (specMaps (S.single 0)).card := by
    have hcard := Finset.card_le_card (specMaps_subset_single S 0)
    omega
  have hdistFun {r : ℕ} (F : LongCodePoint (m * m) (2 * n) → ℝ)
      (T : PairingSpec n r) (hT : 0 < (specMaps T).card) :
      (∑ z : LongCodePoint (m * m) (2 * n),
          pullbackDistSpec (m * m) T z * F z) *
          ((specMaps T).card : ℝ) * (m * m : ℝ) ^ n =
        ∑ π ∈ specMaps T, ∑ x : LongCodePoint (m * m) n, F (pullback π.1 x) := by
    have hSpecT := sum_specCount_mul (m := m * m) T F
    have hcard : (Fintype.card (LongCodePoint (m * m) n) : ℝ) = (m * m : ℝ) ^ n := by
      rw [card_longCodePoint]
      push_cast
      rfl
    have hT0 : ((specMaps T).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hT)
    rw [← hSpecT]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pullbackDistSpec_eq_specCount, hcard]
    field_simp
  set_option maxHeartbeats 1000000 in
  have htypPoint (z : LongCodePoint (m * m) (2 * n)) :
      pullbackDistSpec (m * m) S z * Htyp z ≤
        Cpull * (pullbackDistSpec (m * m) (S.single 0) z * H z) := by
    by_cases htyp : productTypical z
    · change (∀ s : ZMod (m * m),
        2 * n ≤ 20 * (m * m) * symbolCount z s) at htyp
      have hcomp := hpull n S 0 z htyp
      have hmul := mul_le_mul_of_nonneg_right hcomp (hH_nonneg z)
      dsimp [Htyp]
      rw [ite_eq_left htyp]
      simpa only [mul_assoc] using hmul
    · dsimp [Htyp]
      rw [ite_eq_right htyp]
      have hnon := mul_nonneg hCpull.le
        (mul_nonneg (pullbackDistSpec_nonneg (m * m) (S.single 0) z)
          (hH_nonneg z))
      rw [mul_zero]
      exact hnon
  set_option maxHeartbeats 1000000 in
  have htypSource (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) ≤
        Cpull * (((specMaps S).card : ℝ) * (m * m : ℝ) ^ n) *
          ∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) (S.single 0) z * H z := by
    have hmu :
        (∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) S z * Htyp z) ≤
          Cpull * ∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) (S.single 0) z * H z := by
      calc
        (∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) S z * Htyp z) ≤
            ∑ z : LongCodePoint (m * m) (2 * n),
              Cpull * (pullbackDistSpec (m * m) (S.single 0) z * H z) := by
                exact Finset.sum_le_sum
                  (s := (univ : Finset (LongCodePoint (m * m) (2 * n))))
                  (f := fun z => pullbackDistSpec (m * m) S z * Htyp z)
                  (g := fun z => Cpull *
                    (pullbackDistSpec (m * m) (S.single 0) z * H z))
                  (fun z hz => htypPoint z)
        _ = Cpull * ∑ z : LongCodePoint (m * m) (2 * n),
              pullbackDistSpec (m * m) (S.single 0) z * H z := by
                rw [Finset.mul_sum]
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) =
          (∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) S z * Htyp z) *
              ((specMaps S).card : ℝ) * (m * m : ℝ) ^ n :=
        (hdistFun Htyp S hSpos).symm
      _ ≤ (Cpull * ∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) (S.single 0) z * H z) *
              (((specMaps S).card : ℝ) * (m * m : ℝ) ^ n) := by
        have hfactor : 0 ≤ ((specMaps S).card : ℝ) * (m * m : ℝ) ^ n :=
          mul_nonneg (Nat.cast_nonneg _) (pow_pos (mul_pos hm0 hm0) n).le
        have hmul := mul_le_mul_of_nonneg_right hmu hfactor
        simpa only [mul_assoc] using hmul
      _ = Cpull * (((specMaps S).card : ℝ) * (m * m : ℝ) ^ n) *
          ∑ z : LongCodePoint (m * m) (2 * n),
            pullbackDistSpec (m * m) (S.single 0) z * H z := by
        ring
  have hbadRaw
      (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) ≤
        Mbad * ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
          U (pullback π.1 x) ^ 2 := by
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) =
          ∑ π ∈ specMaps S, ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
            if ¬productTypical (pairPointEquiv e
                (pullback π.1 x₁, pullback π.1 x₂)) then
              U (pullback π.1 x₁) * U (pullback π.1 x₂) else 0 := by
        refine Finset.sum_congr rfl fun π hπ => ?_
        rw [← hpairBad π]
      _ ≤ ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
          U (pullback π.1 x) ^ 2 * Mbad := hbadSource hlarge
      _ = Mbad * ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
          U (pullback π.1 x) ^ 2 := by
        calc
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
              U (pullback π.1 x) ^ 2 * Mbad) =
              ∑ π ∈ specMaps S,
                (∑ x : LongCodePoint m n, U (pullback π.1 x) ^ 2) * Mbad := by
                  refine Finset.sum_congr rfl fun π hπ => ?_
                  rw [Finset.sum_mul]
          _ = (∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
              U (pullback π.1 x) ^ 2) * Mbad := by
                rw [Finset.sum_mul]
          _ = Mbad * ∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
              U (pullback π.1 x) ^ 2 := by ring
  have htypNormalized (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
        Cpull * ((∑ π ∈ specMaps (S.single 0),
            ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps (S.single 0)).card : ℝ))) := by
    have hsinglePos' := hsinglePos hSpos
    have hcardXpos : 0 < (Fintype.card (LongCodePoint m n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hDpos : 0 < (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 := by
      positivity
    have hcardSreal : 0 < ((specMaps S).card : ℝ) := by exact_mod_cast hSpos
    have hcardSinglereal : 0 < ((specMaps (S.single 0)).card : ℝ) := by
      exact_mod_cast hsinglePos'
    have hdenS : 0 < (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
        ((specMaps S).card : ℝ) := mul_pos hDpos hcardSreal
    have hdenSingle : 0 <
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
          ((specMaps (S.single 0)).card : ℝ) := mul_pos hDpos hcardSinglereal
    have hsingleHdist := hdistFun H (S.single 0) hsinglePos'
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
          (Cpull * (((specMaps S).card : ℝ) * (m * m : ℝ) ^ n) *
            ∑ z : LongCodePoint (m * m) (2 * n),
              pullbackDistSpec (m * m) (S.single 0) z * H z) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) := by
                exact div_le_div_of_nonneg_right (htypSource hSpos) hdenS.le
      _ = Cpull * ((∑ π ∈ specMaps (S.single 0),
            ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps (S.single 0)).card : ℝ))) := by
              let D : ℝ :=
                (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
              let cS : ℝ := (specMaps S).card
              let c1 : ℝ := (specMaps (S.single 0)).card
              let L : ℝ := (m * m : ℝ) ^ n
              let M : ℝ := ∑ z : LongCodePoint (m * m) (2 * n),
                pullbackDistSpec (m * m) (S.single 0) z * H z
              let T : ℝ := ∑ π ∈ specMaps (S.single 0),
                ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)
              have hT : M * c1 * L = T := by
                dsimp [M, c1, L, T]
                exact hsingleHdist
              have hcS0 : cS ≠ 0 := by simpa [cS] using hcardSreal.ne'
              have hc10 : c1 ≠ 0 := by simpa [c1] using hcardSinglereal.ne'
              have hD0 : D ≠ 0 := by simpa [D] using hDpos.ne'
              have hcancel :
                  (Cpull * (cS * L) * M) / (D * cS) =
                    Cpull * (T / (D * c1)) := by
                rw [← hT]
                field_simp [hdenS.ne', hdenSingle.ne', hcS0, hc10, hD0]
              change (Cpull * (cS * L) * M) / (D * cS) =
                Cpull * (T / (D * c1))
              exact hcancel
  have havg4 :
      (∑ z : LongCodePoint m (2 * n), g z ^ 4) / (m : ℝ) ^ (2 * n) =
        Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
    rw [Probability.avg, card_longCodePoint]
    push_cast
    rfl
  have havg4_nonneg :
      0 ≤ Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
    rw [← havg4]
    positivity
  have hsourceDecomp :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) +
        ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x) =
      ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          H (pullback π.1 x) := by
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Htyp (pullback π.1 x)) +
          ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
            Hbad (pullback π.1 x) =
          ∑ π ∈ specMaps S,
            (∑ x : LongCodePoint (m * m) n, Htyp (pullback π.1 x) +
              ∑ x : LongCodePoint (m * m) n, Hbad (pullback π.1 x)) := by
                rw [Finset.sum_add_distrib]
      _ = ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
            (Htyp (pullback π.1 x) + Hbad (pullback π.1 x)) := by
              apply Finset.sum_congr rfl
              intro π hπ
              rw [Finset.sum_add_distrib]
      _ = ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
            H (pullback π.1 x) := by
              apply Finset.sum_congr rfl
              intro π hπ
              apply Finset.sum_congr rfl
              intro x hx
              exact hHsplit (pullback π.1 x) |>.symm
  have hcardXpow :
      (Fintype.card (LongCodePoint m n) : ℝ) = (m : ℝ) ^ n := by
    rw [card_longCodePoint]
    push_cast
    rfl
  have hpow2 : (m : ℝ) ^ (2 * n) = ((m : ℝ) ^ n) ^ 2 := by
    rw [show 2 * n = n * 2 by omega, pow_mul]
  have hbadBase
      (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2)
      (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
        6400 * Csingle * Ccond * (m : ℝ) ^ 7 *
          ((∑ z : LongCodePoint m (2 * n), g z ^ 4) /
            (m : ℝ) ^ (2 * n)) / (n : ℝ) := by
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
    have hpowpos : 0 < (m : ℝ) ^ (2 * n) := pow_pos hm0 _
    have hUdiv :
        (∑ z : LongCodePoint m (2 * n), U z ^ 2) / (m : ℝ) ^ (2 * n) ≤
          (16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4) /
            (m : ℝ) ^ (2 * n) :=
      div_le_div_of_nonneg_right hUglobal hpowpos.le
    have hfactorU : 0 ≤ Csingle * Ccond *
        (((specMaps S).card : ℝ) * (m : ℝ) ^ n) := by
      exact mul_nonneg (mul_nonneg hCsingle.le hCcond.le)
        (mul_nonneg (Nat.cast_nonneg _) (pow_pos hm0 n).le)
    have hUsource' :
        (∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
            U (pullback π.1 x) ^ 2) ≤
          Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
            ((16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4) /
              (m : ℝ) ^ (2 * n)) := by
      calc
        (∑ π ∈ specMaps S, ∑ x : LongCodePoint m n,
            U (pullback π.1 x) ^ 2) ≤
            Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
              ((∑ z : LongCodePoint m (2 * n), U z ^ 2) /
                (m : ℝ) ^ (2 * n)) := hsourceU hlarge hSpos
        _ ≤ Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
              ((16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4) /
                (m : ℝ) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hUdiv hfactorU
    have hMbad : 0 ≤ Mbad := by
      dsimp [Mbad]
      positivity
    have hraw :
        (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
            Hbad (pullback π.1 x)) ≤
          Mbad * (Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
            ((16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4) /
              (m : ℝ) ^ (2 * n))) :=
      (hbadRaw hlarge).trans (mul_le_mul_of_nonneg_left hUsource' hMbad)
    have hden : 0 <
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
          ((specMaps S).card : ℝ) := by
      have hcard : 0 < (Fintype.card (LongCodePoint m n) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hcardS : 0 < ((specMaps S).card : ℝ) := by exact_mod_cast hSpos
      exact mul_pos (sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hm0) hcard)) hcardS
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
          (Mbad * (Csingle * Ccond * (((specMaps S).card : ℝ) * (m : ℝ) ^ n) *
            ((16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4) /
              (m : ℝ) ^ (2 * n)))) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) :=
        div_le_div_of_nonneg_right hraw hden.le
      _ = 6400 * Csingle * Ccond * (m : ℝ) ^ 7 *
          ((∑ z : LongCodePoint m (2 * n), g z ^ 4) /
            (m : ℝ) ^ (2 * n)) / (n : ℝ) := by
            rw [hcardXpow, hpow2]
            dsimp [Mbad]
            let q : ℝ := (m : ℝ) ^ n
            let c : ℝ := (specMaps S).card
            let G : ℝ := ∑ z : LongCodePoint m (2 * n), g z ^ 4
            let N : ℝ := n
            have hq : q ≠ 0 := by dsimp [q]; positivity
            have hc : c ≠ 0 := by
              dsimp [c]
              exact_mod_cast (Nat.ne_of_gt hSpos)
            have hN : N ≠ 0 := by
              dsimp [N]
              exact hnreal
            change
              (1600 * (m : ℝ) ^ 7 / N * q *
                (Csingle * Ccond * (c * q) *
                  (16 * (m : ℝ) ^ 2 * G / q ^ 2))) /
                  ((2 * (m : ℝ) * q) ^ 2 * c) =
                6400 * Csingle * Ccond * (m : ℝ) ^ 7 *
                  (G / q ^ 2) / N
            field_simp [hq, hc, hN, hm0.ne'] ; ring
  have hbadNormalized
      (hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2)
      (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
        Clarge / ((n : ℝ) + 1) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hnpos))
    have hfrac : (1 : ℝ) / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
      apply (div_le_div_iff₀ hnreal (by positivity)).2
      nlinarith
    let A : ℝ := 6400 * Csingle * Ccond * (m : ℝ) ^ 7
    have hA : 0 ≤ A := by
      dsimp [A]
      positivity
    have hcoef : A / (n : ℝ) ≤ Clarge / ((n : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hfrac hA
      calc
        A / (n : ℝ) = A * ((1 : ℝ) / (n : ℝ)) := by ring
        _ ≤ A * (2 / ((n : ℝ) + 1)) := hmul
        _ = Clarge / ((n : ℝ) + 1) := by
          dsimp [A, Clarge]
          ring
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          Hbad (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
          6400 * Csingle * Ccond * (m : ℝ) ^ 7 *
            ((∑ z : LongCodePoint m (2 * n), g z ^ 4) /
              (m : ℝ) ^ (2 * n)) / (n : ℝ) := hbadBase hlarge hSpos
      _ = (A / (n : ℝ)) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
            rw [havg4]
            dsimp [A]
            ring
      _ ≤ Clarge / ((n : ℝ) + 1) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
            exact mul_le_mul_of_nonneg_right hcoef havg4_nonneg
  have ha : 0 < a := by
    dsimp [a]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact mul_pos hK (Real.log_pos hm1)
  have hsmallBound
      (hnot : ¬(4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2)) :
      (n : ℝ) ≤ (Nsmall : ℝ) := by
    have hxsmall : (n : ℝ) / m < 2 + 4 / a + 16 * a := by
      by_contra hx
      have hxge : 2 + 4 / a + 16 * a ≤ (n : ℝ) / m := le_of_not_gt hx
      have hx2 : 2 ≤ (n : ℝ) / m := by
        have hnon : 0 ≤ 4 / a + 16 * a := by positivity
        nlinarith
      have hfour : 4 / a ≤ (n : ℝ) / m := by
        have hnon : 0 ≤ 2 + 16 * a := by positivity
        nlinarith
      have hfirst : 4 ≤ a * ((n : ℝ) / m) := by
        have hmul := (div_le_iff₀ ha).mp hfour
        nlinarith
      have hsixteen : 16 * a ≤ (n : ℝ) / m := by
        have hnon : 0 ≤ 2 + 4 / a := by positivity
        nlinarith
      have hxnon : 0 ≤ (n : ℝ) / m := by linarith
      have hhalf : (n : ℝ) / m / 2 ≤ (n : ℝ) / m - 1 := by linarith
      have hsq := mul_self_le_mul_self (by linarith : 0 ≤ (n : ℝ) / m / 2) hhalf
      have hmul := mul_le_mul_of_nonneg_right hsixteen hxnon
      have hthird : 4 * (a * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2 := by
        nlinarith [hsq, hmul]
      apply hnot
      refine ⟨?_, hx2, ?_⟩
      · change 4 ≤ a * ((n : ℝ) / m)
        exact hfirst
      · change 4 * (a * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2
        exact hthird
    have hnlt : (n : ℝ) < (m : ℝ) * (2 + 4 / a + 16 * a) := by
      have hmul := (div_lt_iff₀ hm0).mp hxsmall
      simpa [mul_comm] using hmul
    have hceil : (m : ℝ) * (2 + 4 / a + 16 * a) ≤ (Nsmall : ℝ) := by
      dsimp [Nsmall]
      exact Nat.le_ceil _
    exact hnlt.le.trans hceil
  have hcrudeNormalized (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
        4 * (m : ℝ) ^ (2 * n) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
    have hcardX : 0 < (Fintype.card (LongCodePoint m n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcardS : 0 < ((specMaps S).card : ℝ) := by exact_mod_cast hSpos
    have hden : 0 <
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
          ((specMaps S).card : ℝ) :=
      mul_pos (sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hm0) hcardX)) hcardS
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
          (((specMaps S).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) ^ 2 *
            (16 * (m : ℝ) ^ 2 * ∑ z : LongCodePoint m (2 * n), g z ^ 4)) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) :=
        div_le_div_of_nonneg_right hcrudeSource hden.le
      _ = 4 * ∑ z : LongCodePoint m (2 * n), g z ^ 4 := by
            let X : ℝ := (Fintype.card (LongCodePoint m n) : ℝ)
            let c : ℝ := (specMaps S).card
            let G : ℝ := ∑ z : LongCodePoint m (2 * n), g z ^ 4
            have hX : X ≠ 0 := by simpa [X] using hcardX.ne'
            have hc : c ≠ 0 := by simpa [c] using hcardS.ne'
            change (c * X ^ 2 * (16 * (m : ℝ) ^ 2 * G)) /
                ((2 * (m : ℝ) * X) ^ 2 * c) = 4 * G
            field_simp [hX, hc, hm0.ne'] ; ring
      _ = 4 * (m : ℝ) ^ (2 * n) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
            rw [← havg4]
            field_simp [hpow2, hm0.ne']
  have hsmallCoeff (hnle : (n : ℝ) ≤ (Nsmall : ℝ)) :
      4 * (m : ℝ) ^ (2 * n) ≤ Csmall / ((n : ℝ) + 1) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hnleNat : n ≤ Nsmall := by exact_mod_cast hnle
    have hpowle : (m : ℝ) ^ (2 * n) ≤ (m : ℝ) ^ (2 * Nsmall) :=
      pow_le_pow_right₀ hm1 (by omega)
    have hbase : 4 * (m : ℝ) ^ (2 * n) ≤
        4 * (m : ℝ) ^ (2 * Nsmall) :=
      mul_le_mul_of_nonneg_left hpowle (by norm_num)
    apply (le_div_iff₀ (by positivity)).2
    calc
      4 * (m : ℝ) ^ (2 * n) * ((n : ℝ) + 1) ≤
          4 * (m : ℝ) ^ (2 * Nsmall) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ ≤ 4 * (m : ℝ) ^ (2 * Nsmall) * ((Nsmall : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left
        · linarith
        · positivity
      _ = Csmall := by
        dsimp [Csmall]
  have hsmallNormalized
      (hnot : ¬(4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2))
      (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
        Csmall / ((n : ℝ) + 1) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
    have hnle := hsmallBound hnot
    calc
      (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
          H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps S).card : ℝ)) ≤
          4 * (m : ℝ) ^ (2 * n) *
            Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) :=
        hcrudeNormalized hSpos
      _ ≤ Csmall / ((n : ℝ) + 1) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) :=
        mul_le_mul_of_nonneg_right (hsmallCoeff hnle) havg4_nonneg
  have hsingleNormalized (hSpos : 0 < (specMaps S).card) :
      (∑ π ∈ specMaps (S.single 0),
          longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
          ((specMaps (S.single 0)).card : ℝ) =
        (∑ π ∈ specMaps (S.single 0),
            ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps (S.single 0)).card : ℝ)) := by
    have hsinglePos' := hsinglePos hSpos
    have hcardX : 0 < (Fintype.card (LongCodePoint m n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcardSingle : 0 < ((specMaps (S.single 0)).card : ℝ) := by
      exact_mod_cast hsinglePos'
    have hD : 0 < (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 :=
      sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hm0) hcardX)
    have hden : 0 < (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
        ((specMaps (S.single 0)).card : ℝ) := mul_pos hD hcardSingle
    calc
      (∑ π ∈ specMaps (S.single 0),
          longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
          ((specMaps (S.single 0)).card : ℝ) =
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ∑ π ∈ specMaps (S.single 0),
              longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps (S.single 0)).card : ℝ)) := by
                let Q : ℝ := ∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
                let D : ℝ :=
                  (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
                let c : ℝ := (specMaps (S.single 0)).card
                have hc : c ≠ 0 := by simpa [c] using hcardSingle.ne'
                have hD' : D ≠ 0 := by simpa [D] using hD.ne'
                change Q / c = (D * Q) / (D * c)
                field_simp [hD', hc]
      _ = (∑ π ∈ specMaps (S.single 0),
            ∑ x : LongCodePoint (m * m) n, H (pullback π.1 x)) /
          ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
            ((specMaps (S.single 0)).card : ℝ)) := by
              rw [hsumSquareSingle]
  have hsingleNonneg :
      0 ≤ (∑ π ∈ specMaps (S.single 0),
          longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
        ((specMaps (S.single 0)).card : ℝ) := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun π hπ => sq_nonneg _
    · exact Nat.cast_nonneg _
  have hCsmall : 0 ≤ Csmall := by
    dsimp [Csmall]
    positivity
  have hClarge : 0 ≤ Clarge := by
    dsimp [Clarge]
    positivity
  by_cases hSpos : 0 < (specMaps S).card
  · have hcardS : 0 < ((specMaps S).card : ℝ) := by exact_mod_cast hSpos
    have hcardX : 0 < (Fintype.card (LongCodePoint m n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hD : 0 <
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 := by
      positivity
    have hden : 0 <
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
          ((specMaps S).card : ℝ) := mul_pos hD hcardS
    have hsourceNorm :
        (∑ π ∈ specMaps S, longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
            ((specMaps S).card : ℝ) =
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              H (pullback π.1 x)) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) := by
      let Q : ℝ := ∑ π ∈ specMaps S,
        longCodeInfluence (restrict g π) (S.tgt 0) ^ 2
      let D : ℝ :=
        (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
      let c : ℝ := (specMaps S).card
      let T : ℝ := ∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
        H (pullback π.1 x)
      have hc : c ≠ 0 := by simpa [c] using hcardS.ne'
      have hD' : D ≠ 0 := by simpa [D] using hD.ne'
      have hQ : D * Q = T := by
        dsimp [D, Q, T]
        exact hsumSquare
      change Q / c = T / (D * c)
      calc
        Q / c = (D * Q) / (D * c) := by
          field_simp [hD', hc]
        _ = T / (D * c) := by rw [hQ]
    have htotalNorm :
        (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
            H (pullback π.1 x)) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) =
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              Htyp (pullback π.1 x)) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) +
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              Hbad (pullback π.1 x)) /
            ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
              ((specMaps S).card : ℝ)) := by
      rw [← add_div, ← hsourceDecomp]
    by_cases hlarge : 4 ≤ K * Real.log (m : ℝ) * ((n : ℝ) / m) ∧
        2 ≤ (n : ℝ) / m ∧
        4 * (K * Real.log (m : ℝ) * ((n : ℝ) / m)) ≤
          ((n : ℝ) / m - 1) ^ 2
    · have hnorm := htypNormalized hSpos
      have hbadnorm := hbadNormalized hlarge hSpos
      have hnorm' :
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              Htyp (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) ≤
            Cpull *
              ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ)) := by
        rw [hsingleNormalized hSpos]
        exact hnorm
      have hsumle :
          (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              Htyp (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) +
            (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
              Hbad (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) ≤
          Cpull *
              ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ)) +
              Clarge / ((n : ℝ) + 1) *
              Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
        exact add_le_add hnorm' hbadnorm
      calc
        (∑ π ∈ specMaps S, longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
              ((specMaps S).card : ℝ) =
            (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
                H (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) := hsourceNorm
        _ =
            (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
                Htyp (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) +
            (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
                Hbad (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) := htotalNorm
        _ ≤ Cpull *
              ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ)) +
            Clarge / ((n : ℝ) + 1) *
              Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := hsumle
        _ ≤ (Cpull + 1) *
              ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ)) +
            (Csmall + Clarge + 1) / ((n : ℝ) + 1) *
              Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
          have hdenN : 0 < (n : ℝ) + 1 := by positivity
          have hslack :
              0 ≤
                (∑ π ∈ specMaps (S.single 0),
                    longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                  ((specMaps (S.single 0)).card : ℝ) +
                  (Csmall + 1) / ((n : ℝ) + 1) *
                    Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
            have hcoef : 0 ≤ Csmall + 1 := by linarith [hCsmall]
            have hfrac : 0 ≤ (Csmall + 1) / ((n : ℝ) + 1) :=
              div_nonneg hcoef (by positivity)
            exact add_nonneg hsingleNonneg
              (mul_nonneg hfrac havg4_nonneg)
          have heq :
              (Cpull + 1) *
                  ((∑ π ∈ specMaps (S.single 0),
                      longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                    ((specMaps (S.single 0)).card : ℝ)) +
                (Csmall + Clarge + 1) / ((n : ℝ) + 1) *
                  Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) =
              Cpull *
                  ((∑ π ∈ specMaps (S.single 0),
                      longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                    ((specMaps (S.single 0)).card : ℝ)) +
                Clarge / ((n : ℝ) + 1) *
                  Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) +
                ((∑ π ∈ specMaps (S.single 0),
                    longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ) +
                  (Csmall + 1) / ((n : ℝ) + 1) *
                    Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4)) := by
            ring
          rw [heq]
          exact le_add_of_nonneg_right hslack
    · have hnle := hsmallBound hlarge
      have hsmallnorm := hsmallNormalized hlarge hSpos
      calc
        (∑ π ∈ specMaps S, longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
              ((specMaps S).card : ℝ) =
            (∑ π ∈ specMaps S, ∑ x : LongCodePoint (m * m) n,
                H (pullback π.1 x)) /
              ((2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2 *
                ((specMaps S).card : ℝ)) := hsourceNorm
        _ ≤ Csmall / ((n : ℝ) + 1) *
              Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := hsmallnorm
        _ ≤ (Cpull + 1) *
              ((∑ π ∈ specMaps (S.single 0),
                  longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                ((specMaps (S.single 0)).card : ℝ)) +
            (Csmall + Clarge + 1) / ((n : ℝ) + 1) *
              Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
          have hdenN : 0 < (n : ℝ) + 1 := by positivity
          have hslack :
              0 ≤
                (Cpull + 1) *
                    ((∑ π ∈ specMaps (S.single 0),
                        longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                      ((specMaps (S.single 0)).card : ℝ)) +
                  (Clarge + 1) / ((n : ℝ) + 1) *
                    Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
            have hcoef : 0 ≤ Cpull + 1 := by linarith [hCpull]
            have hcoef' : 0 ≤ Clarge + 1 := by linarith [hClarge]
            have hfrac : 0 ≤ (Clarge + 1) / ((n : ℝ) + 1) :=
              div_nonneg hcoef' (by positivity)
            exact add_nonneg (mul_nonneg hcoef hsingleNonneg)
              (mul_nonneg hfrac havg4_nonneg)
          have heq :
              (Cpull + 1) *
                  ((∑ π ∈ specMaps (S.single 0),
                      longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                    ((specMaps (S.single 0)).card : ℝ)) +
                (Csmall + Clarge + 1) / ((n : ℝ) + 1) *
                  Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) =
              Csmall / ((n : ℝ) + 1) *
                  Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) +
                ((Cpull + 1) *
                    ((∑ π ∈ specMaps (S.single 0),
                        longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
                      ((specMaps (S.single 0)).card : ℝ)) +
                  (Clarge + 1) / ((n : ℝ) + 1) *
                    Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4)) := by
            ring
          rw [heq]
          exact le_add_of_nonneg_right hslack
  · have hSzero : (specMaps S).card = 0 := Nat.eq_zero_of_not_pos hSpos
    have hSempty : specMaps S = ∅ := Finset.card_eq_zero.mp hSzero
    rw [hSempty]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    have hcoef : 0 ≤ Cpull + 1 := by linarith [hCpull]
    have hcoef' : 0 ≤ Csmall + Clarge + 1 := by linarith [hCsmall, hClarge]
    have hterm1 :
        0 ≤ (Cpull + 1) *
          ((∑ π ∈ specMaps (S.single 0),
              longCodeInfluence (restrict g π) (S.tgt 0) ^ 2) /
            ((specMaps (S.single 0)).card : ℝ)) :=
      mul_nonneg hcoef hsingleNonneg
    have hterm2 :
        0 ≤ (Csmall + Clarge + 1) / ((n : ℝ) + 1) *
          Probability.avg (fun z : LongCodePoint m (2 * n) => g z ^ 4) := by
      exact mul_nonneg (div_nonneg hcoef' (by positivity)) havg4_nonneg
    exact add_nonneg hterm1 hterm2

end

end UniqueGames.RichGames
