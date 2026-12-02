import PCP.BGHSV05.MultiTape.GoodTriple
import PCP.BGHSV05.Coloring.BoundedHalting

/-!
# Multi-tape recursive CSP (BGHSV §4, Lemma 4.6)

This file proves the multi-tape analogue of Lemma 4.6 of Ben-Sasson, Goldreich, Harsha, Sudan
and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*: a `k`-tape machine accepts `y`
within `2·2^t` steps of a window of `8·2^t` cells if and only if a recursive CSP on unknowns
`𝕋_i(j, r)` and shifts `ℍ_i(j)` is satisfiable. The CSP is built by applying the multi-tape form
of Lemma 4.5 (`multiLemma4_5`) at every node of a binary tree of depth `t`. Every cell value
carries a symbol and a shared-state marker on every track, and each track has its own pair of
shifts. The construction follows the single-tape one in `PCP.BGHSV05.Coloring.BoundedHalting`
(`lemma4_6`) track by track; it does not encode the machine into a single tape.

## Main results

* `MultiCSPSatisfies`: Items 3–7 of the CSP.
* `multiAccepts_iff_multiCspSatisfies`: acceptance is equivalent to satisfiability of the CSP.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Multi-track cell triples and the four recursive constraints -/

/-- The value of one cell of a `k`-track window: on each track, a tape symbol and an optional
state marker. -/
abbrev MultiTMCell (Γ Q : Type*) (k : ℕ) := Fin k → Γ × Option Q

/-- The unknowns `𝕋_i(j, r)` at one cell: the cell's values in the three configurations
`σ_I`, `σ_M`, `σ_F` of a good triple. -/
structure MultiConfigTriple (Γ Q : Type*) (k : ℕ) where
  I : MultiTMCell Γ Q k
  M : MultiTMCell Γ Q k
  F : MultiTMCell Γ Q k

/-- The `I`-components of a node's unknowns `𝕋_i(j,·)`, read as a length-`len` configuration. -/
def multiNodeI {Γ Q : Type*} {k : ℕ}
    (x : ℕ → MultiConfigTriple Γ Q k) (len : ℕ) : MultiTMConfig Γ Q k len :=
  fun i j => (x i.val).I j

/-- The `M`-components of a node's unknowns `𝕋_i(j,·)`, read as a length-`len` configuration. -/
def multiNodeM {Γ Q : Type*} {k : ℕ}
    (x : ℕ → MultiConfigTriple Γ Q k) (len : ℕ) : MultiTMConfig Γ Q k len :=
  fun i j => (x i.val).M j

/-- The `F`-components of a node's unknowns `𝕋_i(j,·)`, read as a length-`len` configuration. -/
def multiNodeF {Γ Q : Type*} {k : ℕ}
    (x : ℕ → MultiConfigTriple Γ Q k) (len : ℕ) : MultiTMConfig Γ Q k len :=
  fun i j => (x i.val).F j

/-- The `I`-configuration of a leaf, whose unknowns are indexed by `Fin len`. -/
def multiLeafNodeI {Γ Q : Type*} {k len : ℕ}
    (x : Fin len → MultiConfigTriple Γ Q k) : MultiTMConfig Γ Q k len :=
  fun i j => (x i).I j

/-- The `M`-configuration of a leaf, whose unknowns are indexed by `Fin len`. -/
def multiLeafNodeM {Γ Q : Type*} {k len : ℕ}
    (x : Fin len → MultiConfigTriple Γ Q k) : MultiTMConfig Γ Q k len :=
  fun i j => (x i).M j

/-- The `F`-configuration of a leaf, whose unknowns are indexed by `Fin len`. -/
def multiLeafNodeF {Γ Q : Type*} {k len : ℕ}
    (x : Fin len → MultiConfigTriple Γ Q k) : MultiTMConfig Γ Q k len :=
  fun i j => (x i).F j

/-- The type of the constraints `ψ_0`, `ψ_1`: a predicate on the five parent cells
`𝕋_i(j, r + h·2^{t-i})` (`h < 5`), the child cell, and the per-track shift pairs `ℍ_i(j)`. -/
def MultiPsi01 (Γ Q : Type*) (k : ℕ) : Type _ :=
  (Fin 5 → MultiConfigTriple Γ Q k) → MultiConfigTriple Γ Q k →
    (Fin k → Fin 5 × Fin 5) → Prop

/-- **`ψ_0`** (Item 5, first constraint): on each track `j`, the child `𝕋_{i+1}(2j,·)` is the
parent's `(σ_I, σ_M)` shifted by `h·2^{t-i}`, where `h = (hh j).1` is that track's first shift. -/
def multiPsi0 {Γ Q : Type*} {k : ℕ} : MultiPsi01 Γ Q k :=
  fun p c hh =>
    c.I = (fun j => (p (hh j).1).I j) ∧ c.F = (fun j => (p (hh j).1).M j)

/-- **`ψ_1`** (Item 5, second constraint): on each track `j`, the child `𝕋_{i+1}(2j+1,·)` is
the parent's `(σ_M, σ_F)` shifted by `h'·2^{t-i}`, where `h' = (hh j).2`. -/
def multiPsi1 {Γ Q : Type*} {k : ℕ} : MultiPsi01 Γ Q k :=
  fun p c hh =>
    c.I = (fun j => (p (hh j).2).M j) ∧ c.F = (fun j => (p (hh j).2).F j)

/-- **`ψ_2`** (Item 6, in the form of `ERRATA.md` E8): on each track, a cell in block `b` outside
the fitted window `[h, h + 4)` of the first leg does not change from `σ_I` to `σ_M`, and outside
the window `[h', h' + 4)` of the second leg it does not change from `σ_M` to `σ_F`. -/
def multiPsi2 {Γ Q : Type*} {k : ℕ} :
    MultiConfigTriple Γ Q k → (Fin k → Fin 5 × Fin 5) → ℕ → Prop :=
  fun c hh b =>
    (∀ j, b < (hh j).1.val ∨ (hh j).1.val + 4 ≤ b → c.M j = c.I j) ∧
      (∀ j, b < (hh j).2.val ∨ (hh j).2.val + 4 ≤ b → c.F j = c.M j)

/-- **`ψ_3`** (Item 7): a leaf's eight cells form a good triple for step count `1`. This is the
only constraint that depends on the transition function. -/
def multiPsi3 {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k) :
    (Fin 8 → MultiConfigTriple Γ Q k) → Prop :=
  fun x => MultiGood M 1 (multiLeafNodeI x) (multiLeafNodeM x) (multiLeafNodeF x)

/-! ## The initial multi-track window -/

/-- The input is placed on track `0`; every track has the same initial head and shared state. -/
def multiInitialConfig {Q : Type*} (k K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    MultiTMConfig TapeAlphabet Q k (8 * 2 ^ t) :=
  fun i j =>
    (if 2 * 2 ^ t < i.val then
        if j.val = 0 then inputSymbol K y (i.val - 2 * 2 ^ t - 1) else none
      else none,
      if i.val = 2 * 2 ^ t then some qStart else none)

lemma multiValid_initialConfig {Q : Type*} (k K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    MultiValid (multiInitialConfig k K y qStart t) := by
  refine ⟨qStart, (fun _ => startCell t), ?_, ?_⟩
  · intro j
    simp [multiInitialConfig, startCell]
  · intro j i hi
    have hi' : i ≠ startCell t := by simpa using hi
    have hval : i.val ≠ 2 * 2 ^ t := by
      intro hval
      apply hi'
      apply Fin.ext
      simpa [startCell] using hval
    simp [multiInitialConfig, hval]

lemma multiHead_initialConfig {Q : Type*} (k K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ)
    (hv : MultiValid (multiInitialConfig k K y qStart t)) :
    ∀ j, MultiValid.heads hv j = startCell t := by
  have hheads := MultiValid.eq_heads_of_witness hv
    (h := fun _ => startCell t) (q := qStart) (by
      intro j
      simp [multiInitialConfig, startCell])
  intro j
  exact (congrArg (fun f => f j) hheads).symm

lemma multiSafe_initialConfig {Q : Type*} (k K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ) :
    MultiSafe (multiInitialConfig k K y qStart t) := by
  let hv := multiValid_initialConfig k K y qStart t
  refine ⟨hv, ?_⟩
  intro j
  have hj := congrArg (fun p : Fin (8 * 2 ^ t) => (p : ℕ))
    (multiHead_initialConfig k K y qStart t hv j)
  simp only [startCell] at hj
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

/-- A `k`-tape machine over `TapeAlphabet` together with its start and accepting states. -/
structure MultiBHMachine (Q : Type*) (k : ℕ) where
  M : MultiTuringMachine TapeAlphabet Q k
  qStart : Q
  qAccept : Q

/-- `Mach` accepts `y ∈ {0,1}^K` within the `8·2^t`-cell window: there are `σ_M`, `σ_F` such that
`(multiInitialConfig, σ_M, σ_F)` is a good triple for step count `2^t`, and in `σ_F` every track's
head carries the state `q_accept`. -/
def MultiBHMachine.Accepts {Q : Type*} {k : ℕ} (Mach : MultiBHMachine Q k)
    (K : ℕ) (y : Fin K → Bool) (t : ℕ) : Prop :=
  ∃ σM σF : MultiTMConfig TapeAlphabet Q k (8 * 2 ^ t),
    MultiGood Mach.M (2 ^ t) (multiInitialConfig k K y Mach.qStart t) σM σF ∧
      ∃ hF : MultiValid σF,
        ∀ j, (σF (MultiValid.heads hF j) j).2 = some Mach.qAccept

/-! ## The recursive multi-track CSP -/

/-- **Item 3**: the `I`-components of the root `𝕋_0(0,·)` encode the initial configuration on
input `y`. -/
def MultiCSPInitial {Q : Type*} {k : ℕ} (K : ℕ) (y : Fin K → Bool) (qStart : Q) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k) : Prop :=
  ∀ r : Fin (8 * 2 ^ t),
    (𝕋 0 0 r.val).I = fun j => multiInitialConfig k K y qStart t r j

/-- **Item 4**: every state marker in the `F`-components of the root is either absent or
`q_accept`. Together with validity of `σ_F` this says the final state is `q_accept`. -/
def MultiCSPAccepting {Q : Type*} {k : ℕ} (qAccept : Q) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k) : Prop :=
  ∀ (r : Fin (8 * 2 ^ t)) (j : Fin k),
    ((𝕋 0 0 r.val).F j).2 = none ∨
      ((𝕋 0 0 r.val).F j).2 = some qAccept

/-- **Item 5**: each node decomposes into its two children via `ψ_0` and `ψ_1` and the
shifts `ℍ_i(j)`. -/
def MultiCSPRecursive {Q : Type*} {k : ℕ}
    (ψ₀ ψ₁ : MultiPsi01 TapeAlphabet Q k) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
    (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5) : Prop :=
  ∀ i < t, ∀ j < 2 ^ i, ∀ r < 4 * 2 ^ (t - i),
    ψ₀ (fun h : Fin 5 => 𝕋 i j (r + h.val * 2 ^ (t - i)))
        (𝕋 (i + 1) (2 * j) r) (ℍ i j) ∧
      ψ₁ (fun h : Fin 5 => 𝕋 i j (r + h.val * 2 ^ (t - i)))
        (𝕋 (i + 1) (2 * j + 1) r) (ℍ i j)

/-- **Item 6**: the cells of each node outside the fitted windows do not change, as expressed
by `ψ_2` with the cell's block index `r / 2^{t-i}`. -/
def MultiCSPUnchanged {Q : Type*} {k : ℕ}
    (ψ₂ : MultiConfigTriple TapeAlphabet Q k → (Fin k → Fin 5 × Fin 5) → ℕ → Prop) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
    (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5) : Prop :=
  ∀ i < t, ∀ j < 2 ^ i, ∀ r < 8 * 2 ^ (t - i),
    ψ₂ (𝕋 i j r) (ℍ i j) (r / 2 ^ (t - i))

/-- **Item 7**: every leaf `𝕋_t(j,·)` satisfies `ψ_3`. -/
def MultiCSPLeaves {Q : Type*} {k : ℕ} (ψ₃ : (Fin 8 → MultiConfigTriple TapeAlphabet Q k) → Prop)
    (t : ℕ) (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k) : Prop :=
  ∀ j < 2 ^ t, ψ₃ (fun r : Fin 8 => 𝕋 t j r.val)

/-- The multi-tape Lemma 4.6 CSP: Items 3–7 together, for a given machine, input
`y ∈ {0,1}^K` and size parameter `t`. -/
def MultiCSPSatisfies {Q : Type*} {k : ℕ}
    (ψ₀ ψ₁ : MultiPsi01 TapeAlphabet Q k)
    (ψ₂ : MultiConfigTriple TapeAlphabet Q k → (Fin k → Fin 5 × Fin 5) → ℕ → Prop)
    (ψ₃ : (Fin 8 → MultiConfigTriple TapeAlphabet Q k) → Prop)
    (Mach : MultiBHMachine Q k) (K : ℕ) (y : Fin K → Bool) (t : ℕ)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
    (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5) : Prop :=
  MultiCSPInitial K y Mach.qStart t 𝕋 ∧
    MultiCSPAccepting Mach.qAccept t 𝕋 ∧
    MultiCSPRecursive ψ₀ ψ₁ t 𝕋 ℍ ∧
    MultiCSPUnchanged ψ₂ t 𝕋 ℍ ∧
    MultiCSPLeaves ψ₃ t 𝕋

/-! ## Layer construction -/

/-- One node's unknowns, assembled from a triple of length-`len` configurations, with `junk` at
the out-of-range indices (which no constraint mentions). -/
def multiTripleFun {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) :
    ℕ → MultiConfigTriple Γ Q k :=
  fun n => if h : n < len then
    ⟨(fun j => σI ⟨n, h⟩ j), (fun j => σM ⟨n, h⟩ j), (fun j => σF ⟨n, h⟩ j)⟩
    else junk

lemma multiTripleFun_apply {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) {n : ℕ}
    (h : n < len) :
    multiTripleFun σI σM σF junk n =
      ⟨(fun j => σI ⟨n, h⟩ j), (fun j => σM ⟨n, h⟩ j), (fun j => σF ⟨n, h⟩ j)⟩ :=
  dite_eq_left h

@[simp] lemma multiNodeI_multiTripleFun {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) :
    multiNodeI (multiTripleFun σI σM σF junk) len = σI := by
  funext i j
  change (multiTripleFun σI σM σF junk i.val).I j = σI i j
  rw [multiTripleFun_apply _ _ _ _ i.isLt]

@[simp] lemma multiNodeM_multiTripleFun {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) :
    multiNodeM (multiTripleFun σI σM σF junk) len = σM := by
  funext i j
  change (multiTripleFun σI σM σF junk i.val).M j = σM i j
  rw [multiTripleFun_apply _ _ _ _ i.isLt]

@[simp] lemma multiNodeF_multiTripleFun {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) :
    multiNodeF (multiTripleFun σI σM σF junk) len = σF := by
  funext i j
  change (multiTripleFun σI σM σF junk i.val).F j = σF i j
  rw [multiTripleFun_apply _ _ _ _ i.isLt]

/-- Layer `Li` consists of `n` good triples of step count `L` on `8·L`-cell windows. -/
def MultiLayerGood {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (Li : ℕ → ℕ → MultiConfigTriple Γ Q k) (n L : ℕ) : Prop :=
  ∀ j < n,
    MultiGood M L (multiNodeI (Li j) (8 * L))
      (multiNodeM (Li j) (8 * L)) (multiNodeF (Li j) (8 * L))

/-- The data that `multiLemma4_5` produces at one node `x` of window length `8·(2ℓ)`: the two
children `c0`, `c1`, the per-track shift pairs `hh`, goodness of both children, and the node's
instances of Items 5 and 6. -/
def MultiNodeSpec {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (x c0 c1 : ℕ → MultiConfigTriple Γ Q k)
    (hh : Fin k → Fin 5 × Fin 5) (ℓ : ℕ) : Prop :=
  MultiGood M ℓ (multiNodeI c0 (8 * ℓ)) (multiNodeM c0 (8 * ℓ)) (multiNodeF c0 (8 * ℓ)) ∧
    MultiGood M ℓ (multiNodeI c1 (8 * ℓ)) (multiNodeM c1 (8 * ℓ)) (multiNodeF c1 (8 * ℓ)) ∧
    (∀ r < 4 * (2 * ℓ),
      multiPsi0 (fun h : Fin 5 => x (r + h.val * (2 * ℓ))) (c0 r) hh ∧
        multiPsi1 (fun h : Fin 5 => x (r + h.val * (2 * ℓ))) (c1 r) hh) ∧
    (∀ r < 8 * (2 * ℓ), multiPsi2 (x r) hh (r / (2 * ℓ)))

lemma exists_multiNodeSpec {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (x : ℕ → MultiConfigTriple Γ Q k)
    (hgood : MultiGood M (2 * ℓ) (multiNodeI x (8 * (2 * ℓ)))
      (multiNodeM x (8 * (2 * ℓ))) (multiNodeF x (8 * (2 * ℓ)))) :
    ∃ (c0 c1 : ℕ → MultiConfigTriple Γ Q k) (hh : Fin k → Fin 5 × Fin 5),
      MultiNodeSpec M x c0 c1 hh ℓ := by
  obtain ⟨hd, hd', σI', σM', σF', σI'', σM'', σF'', hg0, hg1, h1, h2, h3⟩ :=
    (multiLemma4_5 M ℓ _ _ _ hgood.1).mp hgood
  refine ⟨multiTripleFun σI' σM' σF' (x 0),
    multiTripleFun σI'' σM'' σF'' (x 0), (fun j => (hd j, hd' j)), ?_, ?_, ?_, ?_⟩
  · simpa using hg0
  · simpa using hg1
  · intro r hr
    have hr' : r < 8 * ℓ := by omega
    rw [multiTripleFun_apply _ _ _ _ hr', multiTripleFun_apply _ _ _ _ hr']
    change
      ((fun j => σI' ⟨r, hr'⟩ j) =
          (fun j => (x (r + (hd j).val * (2 * ℓ))).I j) ∧
        (fun j => σF' ⟨r, hr'⟩ j) =
          (fun j => (x (r + (hd j).val * (2 * ℓ))).M j)) ∧
      ((fun j => σI'' ⟨r, hr'⟩ j) =
          (fun j => (x (r + (hd' j).val * (2 * ℓ))).M j) ∧
        (fun j => σF'' ⟨r, hr'⟩ j) =
          (fun j => (x (r + (hd' j).val * (2 * ℓ))).F j))
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · funext j
        obtain ⟨e1, -, -, -⟩ := h1 ⟨r, hr'⟩ j
        simpa [multiNodeI, Nat.add_comm] using e1
      · funext j
        obtain ⟨-, e2, -, -⟩ := h1 ⟨r, hr'⟩ j
        simpa [multiNodeM, Nat.add_comm] using e2
    · refine ⟨?_, ?_⟩
      · funext j
        obtain ⟨-, -, e3, -⟩ := h1 ⟨r, hr'⟩ j
        simpa [multiNodeM, Nat.add_comm] using e3
      · funext j
        obtain ⟨-, -, -, e4⟩ := h1 ⟨r, hr'⟩ j
        simpa [multiNodeF, Nat.add_comm] using e4
  · intro r hr
    have h2ℓ : 0 < 2 * ℓ := by omega
    refine ⟨?_, ?_⟩
    · intro j hb
      exact h2 ⟨r, hr⟩ j (by
        rcases hb with hb | hb
        · exact Or.inl ((Nat.div_lt_iff_lt_mul h2ℓ).mp hb)
        · exact Or.inr (by
            have h := (Nat.le_div_iff_mul_le h2ℓ).mp hb
            nlinarith [h]))
    · intro j hb
      exact h3 ⟨r, hr⟩ j (by
        rcases hb with hb | hb
        · exact Or.inl ((Nat.div_lt_iff_lt_mul h2ℓ).mp hb)
        · exact Or.inr (by
            have h := (Nat.le_div_iff_mul_le h2ℓ).mp hb
            nlinarith [h]))

/-- Items 5 and 6 for a whole layer `Li` of `n` nodes of window length `8·(2ℓ)`, together with
goodness of the next layer `Li1` of `2n` nodes of window length `8ℓ`. -/
def MultiStepSpec {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (Li Li1 : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (Hi : ℕ → Fin k → Fin 5 × Fin 5) (n ℓ : ℕ) : Prop :=
  MultiLayerGood M Li1 (2 * n) ℓ ∧
    (∀ j < n, ∀ r < 4 * (2 * ℓ),
      multiPsi0 (fun h : Fin 5 => Li j (r + h.val * (2 * ℓ)))
        (Li1 (2 * j) r) (Hi j) ∧
        multiPsi1 (fun h : Fin 5 => Li j (r + h.val * (2 * ℓ)))
          (Li1 (2 * j + 1) r) (Hi j)) ∧
    (∀ j < n, ∀ r < 8 * (2 * ℓ), multiPsi2 (Li j r) (Hi j) (r / (2 * ℓ)))

lemma exists_multiStepSpec {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (Li : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (n ℓ : ℕ) (hℓ : 0 < ℓ) (hgood : MultiLayerGood M Li n (2 * ℓ)) :
    ∃ (Li1 : ℕ → ℕ → MultiConfigTriple Γ Q k)
      (Hi : ℕ → Fin k → Fin 5 × Fin 5), MultiStepSpec M Li Li1 Hi n ℓ := by
  have key : ∀ j : ℕ, ∃ (c0 c1 : ℕ → MultiConfigTriple Γ Q k)
      (hh : Fin k → Fin 5 × Fin 5), j < n → MultiNodeSpec M (Li j) c0 c1 hh ℓ := by
    intro j
    by_cases hj : j < n
    · obtain ⟨c0, c1, hh, hspec⟩ := exists_multiNodeSpec M ℓ hℓ (Li j) (hgood j hj)
      exact ⟨c0, c1, hh, fun _ => hspec⟩
    · exact ⟨Li j, Li j, (fun _ => (0, 0)), fun h => absurd h hj⟩
  choose c0 c1 hh hspec using key
  refine ⟨fun j' r => if j' % 2 = 0 then c0 (j' / 2) r else c1 (j' / 2) r,
    hh, ?_, ?_, ?_⟩
  · intro j' hj'
    have hjn : j' / 2 < n := by omega
    by_cases hp : j' % 2 = 0
    · simpa [hp] using (hspec (j' / 2) hjn).1
    · simpa [hp] using (hspec (j' / 2) hjn).2.1
  · intro j hj r hr
    have e0 : (2 * j) % 2 = 0 := by omega
    have e0' : (2 * j) / 2 = j := by omega
    have e1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have e1' : (2 * j + 1) / 2 = j := by omega
    simpa [e0, e0', e1, e1'] using (hspec j hj).2.2.1 r hr
  · intro j hj r hr
    exact (hspec j hj).2.2.2 r hr

/-- A choice of next layer and shifts satisfying `MultiStepSpec`, when one exists. -/
noncomputable def multiStepLayer {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (Li : ℕ → ℕ → MultiConfigTriple Γ Q k) (n ℓ : ℕ) :
    (ℕ → ℕ → MultiConfigTriple Γ Q k) × (ℕ → Fin k → Fin 5 × Fin 5) :=
  haveI : Decidable (∃ p : (ℕ → ℕ → MultiConfigTriple Γ Q k) ×
      (ℕ → Fin k → Fin 5 × Fin 5), MultiStepSpec M Li p.1 p.2 n ℓ) :=
    Classical.propDecidable _
  if h : ∃ p : (ℕ → ℕ → MultiConfigTriple Γ Q k) ×
      (ℕ → Fin k → Fin 5 × Fin 5), MultiStepSpec M Li p.1 p.2 n ℓ then
    h.choose
  else (Li, fun _ _ => (0, 0))

lemma multiStepLayer_spec {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (Li : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (n ℓ : ℕ) (hℓ : 0 < ℓ) (hgood : MultiLayerGood M Li n (2 * ℓ)) :
    MultiStepSpec M Li (multiStepLayer M Li n ℓ).1 (multiStepLayer M Li n ℓ).2 n ℓ := by
  have hex : ∃ p : (ℕ → ℕ → MultiConfigTriple Γ Q k) ×
      (ℕ → Fin k → Fin 5 × Fin 5), MultiStepSpec M Li p.1 p.2 n ℓ := by
    obtain ⟨a, b, hab⟩ := exists_multiStepSpec M Li n ℓ hℓ hgood
    exact ⟨(a, b), hab⟩
  unfold multiStepLayer
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Layer `i` of the tree of unknowns, obtained from `root` by `i` applications of
`multiStepLayer`; layer `i` has `2^i` nodes of window length `8·2^{t-i}`. -/
noncomputable def multiBuildLayer {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (t : ℕ) (root : ℕ → ℕ → MultiConfigTriple Γ Q k) :
    ℕ → (ℕ → ℕ → MultiConfigTriple Γ Q k)
  | 0 => root
  | i + 1 => (multiStepLayer M (multiBuildLayer M t root i)
      (2 ^ i) (2 ^ (t - (i + 1)))).1

/-- The shifts `ℍ_i(·)` chosen when building layer `i + 1` from layer `i`. -/
noncomputable def multiBuildH {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (t : ℕ) (root : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (i : ℕ) : ℕ → Fin k → Fin 5 × Fin 5 :=
  (multiStepLayer M (multiBuildLayer M t root i) (2 ^ i)
    (2 ^ (t - (i + 1)))).2

/-- The root layer: every node index carries the triple `(σI, σM, σF)`. -/
def multiRootLayer {Γ Q : Type*} {k len : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k len) (junk : MultiConfigTriple Γ Q k) :
    ℕ → ℕ → MultiConfigTriple Γ Q k :=
  fun _ => multiTripleFun σI σM σF junk

lemma multiLayerGood_rootLayer {Γ Q : Type*} {k : ℕ}
    (M : MultiTuringMachine Γ Q k) {L : ℕ}
    (σI σM σF : MultiTMConfig Γ Q k (8 * L)) (junk : MultiConfigTriple Γ Q k)
    (n : ℕ) (hgood : MultiGood M L σI σM σF) :
    MultiLayerGood M (multiRootLayer σI σM σF junk) n L := by
  intro j _
  simpa [multiRootLayer] using hgood

lemma multiBuildLayer_good {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (t : ℕ)
    (root : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (hroot : MultiLayerGood M root 1 (2 ^ t)) :
    ∀ i ≤ t, MultiLayerGood M (multiBuildLayer M t root i) (2 ^ i) (2 ^ (t - i)) := by
  intro i
  induction i with
  | zero =>
      intro _
      simpa [multiBuildLayer] using hroot
  | succ i ih =>
      intro hle
      have hpow : (2 : ℕ) ^ (t - i) = 2 * 2 ^ (t - (i + 1)) := by
        have h : t - i = (t - (i + 1)) + 1 := by omega
        rw [h, pow_succ]
        ring
      have hgood : MultiLayerGood M (multiBuildLayer M t root i) (2 ^ i)
          (2 * 2 ^ (t - (i + 1))) := by
        rw [← hpow]
        exact ih (by omega)
      have hstep := multiStepLayer_spec M (multiBuildLayer M t root i) (2 ^ i)
        (2 ^ (t - (i + 1))) (Nat.two_pow_pos _) hgood
      have hnext := hstep.1
      have hpow2 : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
      rw [hpow2]
      exact hnext

private lemma multiTwoPowSubSucc {t i : ℕ} (hi : i < t) :
    (2 : ℕ) ^ (t - i) = 2 * 2 ^ (t - (i + 1)) := by
  have h : t - i = (t - (i + 1)) + 1 := by omega
  rw [h, pow_succ]
  ring

/-- The forward direction of the multi-tape Lemma 4.6: if `Mach` accepts `y`, the CSP is
satisfiable. -/
theorem accepts_to_multiCspSatisfies {Q : Type*} {k : ℕ} [NeZero k]
    (Mach : MultiBHMachine Q k) (t K : ℕ) (y : Fin K → Bool)
    (hacc : Mach.Accepts K y t) :
    ∃ (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
      (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5),
      MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
        Mach K y t 𝕋 ℍ := by
  obtain ⟨σM, σF, hgood, hF, hacc4⟩ := hacc
  let σI := multiInitialConfig k K y Mach.qStart t
  set root := multiRootLayer σI σM σF
      ⟨(fun j => σI (startCell t) j), (fun j => σM (startCell t) j),
        (fun j => σF (startCell t) j)⟩ with hroot_def
  have hroot : MultiLayerGood Mach.M root 1 (2 ^ t) :=
    multiLayerGood_rootLayer Mach.M _ _ _ _ 1 hgood
  refine ⟨multiBuildLayer Mach.M t root, multiBuildH Mach.M t root, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    show (root 0 r.val).I = fun j => multiInitialConfig k K y Mach.qStart t r j
    rw [hroot_def]
    simp only [multiRootLayer, multiTripleFun_apply _ _ _ _ r.isLt]
    dsimp [σI]
  · intro r j
    show ((root 0 r.val).F j).2 = none ∨
      ((root 0 r.val).F j).2 = some Mach.qAccept
    rw [hroot_def]
    simp only [multiRootLayer, multiTripleFun_apply _ _ _ _ r.isLt]
    change (σF r j).2 = none ∨ (σF r j).2 = some Mach.qAccept
    by_cases hr : r = MultiValid.heads hF j
    · subst r
      exact Or.inr (hacc4 j)
    · exact Or.inl ((MultiValid.spec hF).2 j r hr)
  · intro i hi j hj r hr
    have hpow := multiTwoPowSubSucc (t := t) hi
    have hstep := multiStepLayer_spec Mach.M (multiBuildLayer Mach.M t root i)
      (2 ^ i) (2 ^ (t - (i + 1))) (Nat.two_pow_pos _)
      (by rw [← hpow]; exact multiBuildLayer_good Mach.M t root hroot i (by omega))
    have hres := hstep.2.1 j hj r (by rw [← hpow]; exact hr)
    rw [hpow]
    exact hres
  · intro i hi j hj r hr
    have hpow := multiTwoPowSubSucc (t := t) hi
    have hstep := multiStepLayer_spec Mach.M (multiBuildLayer Mach.M t root i)
      (2 ^ i) (2 ^ (t - (i + 1))) (Nat.two_pow_pos _)
      (by rw [← hpow]; exact multiBuildLayer_good Mach.M t root hroot i (by omega))
    have hres := hstep.2.2 j hj r (by rw [← hpow]; exact hr)
    rw [hpow]
    exact hres
  · intro j hj
    have hleaf := multiBuildLayer_good Mach.M t root hroot t (le_refl t) j (by simpa using hj)
    rw [Nat.sub_self, pow_zero] at hleaf
    change MultiGood Mach.M 1
      (multiNodeI (multiBuildLayer Mach.M t root t j) 8)
        (multiNodeM (multiBuildLayer Mach.M t root t j) 8)
        (multiNodeF (multiBuildLayer Mach.M t root t j) 8)
    exact hleaf

/-! ## Reverse implication -/

/-- Every node of the layer has, on every track, a head cell carrying one common state in its
`I`-configuration. -/
def MultiLayerHead {Γ Q : Type*} {k : ℕ}
    (Li : ℕ → ℕ → MultiConfigTriple Γ Q k) (n L : ℕ) : Prop :=
  ∀ j < n, ∃ (q : Q) (heads : Fin k → Fin (8 * L)),
    ∀ track, (multiNodeI (Li j) (8 * L) (heads track) track).2 = some q

/-- Every node of the layer satisfies the two `L`-step successor relations, provided its
`I`-configuration is valid. -/
def MultiLayerSteps {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k)
    (Li : ℕ → ℕ → MultiConfigTriple Γ Q k) (n L : ℕ) : Prop :=
  ∀ j < n, MultiValid (multiNodeI (Li j) (8 * L)) →
    MultiIsNthSuccessor M L (multiNodeI (Li j) (8 * L)) (multiNodeM (Li j) (8 * L)) ∧
      MultiIsNthSuccessor M L (multiNodeM (Li j) (8 * L)) (multiNodeF (Li j) (8 * L))

/-- Items 5 and 6 between two consecutive layers, with no goodness claim attached (contrast
`MultiStepSpec`). -/
def MultiStepCons {Γ Q : Type*} {k : ℕ}
    (Li Li1 : ℕ → ℕ → MultiConfigTriple Γ Q k)
    (Hi : ℕ → Fin k → Fin 5 × Fin 5) (n ℓ : ℕ) : Prop :=
  (∀ j < n, ∀ r < 4 * (2 * ℓ),
      multiPsi0 (fun h : Fin 5 => Li j (r + h.val * (2 * ℓ)))
        (Li1 (2 * j) r) (Hi j) ∧
        multiPsi1 (fun h : Fin 5 => Li j (r + h.val * (2 * ℓ)))
          (Li1 (2 * j + 1) r) (Hi j)) ∧
    (∀ j < n, ∀ r < 8 * (2 * ℓ), multiPsi2 (Li j r) (Hi j) (r / (2 * ℓ)))

lemma multiLayerHead_of_stepCons {Γ Q : Type*} {k : ℕ}
    {Li Li1 : ℕ → ℕ → MultiConfigTriple Γ Q k}
    {Hi : ℕ → Fin k → Fin 5 × Fin 5} {n ℓ : ℕ}
    (hcons : MultiStepCons Li Li1 Hi n ℓ)
    (hhead : MultiLayerHead Li1 (2 * n) ℓ) :
    MultiLayerHead Li n (2 * ℓ) := by
  intro j hj
  obtain ⟨q, childHeads, hchildHead⟩ := hhead (2 * j) (by omega)
  let parentHeads : Fin k → Fin (8 * (2 * ℓ)) := fun track =>
    ⟨(Hi j track).1.val * (2 * ℓ) + (childHeads track).val, by
      have h5 : (Hi j track).1.val ≤ 4 := by omega
      have hc := (childHeads track).isLt
      have hoff : (Hi j track).1.val * (2 * ℓ) ≤ 8 * ℓ := by
        calc
          (Hi j track).1.val * (2 * ℓ) ≤ 4 * (2 * ℓ) :=
            Nat.mul_le_mul_right _ h5
          _ = 8 * ℓ := by ring
      omega⟩
  refine ⟨q, parentHeads, ?_⟩
  intro track
  have hp : (childHeads track).val < 4 * (2 * ℓ) := by
    have hc := (childHeads track).isLt
    omega
  have hpsi := (hcons.1 j hj (childHeads track).val hp).1
  change
    (Li1 (2 * j) (childHeads track).val).I =
        (fun r => (Li j ((childHeads track).val + (Hi j r).1.val * (2 * ℓ))).I r) ∧
      (Li1 (2 * j) (childHeads track).val).F =
        (fun r => (Li j ((childHeads track).val + (Hi j r).1.val * (2 * ℓ))).M r) at hpsi
  have hcell := congrFun hpsi.1 track
  have hheadCell := hchildHead track
  change ((Li1 (2 * j) (childHeads track).val).I track).2 = some q at hheadCell
  rw [hcell] at hheadCell
  simpa [parentHeads, multiNodeI, Nat.add_comm] using hheadCell

lemma multiIsNthSuccessor_of_child {Γ Q : Type*} {k : ℕ} [NeZero k]
    {M : MultiTuringMachine Γ Q k} {ℓ : ℕ} (off : Fin k → ℕ)
    {σ σ' : MultiTMConfig Γ Q k (8 * (2 * ℓ))}
    {c : ℕ → MultiConfigTriple Γ Q k}
    (hoff : ∀ j, off j + 8 * ℓ ≤ 8 * (2 * ℓ))
    (hvalid : MultiValid σ)
    (hI : multiNodeI c (8 * ℓ) = σ.restrict off hoff)
    (hF : multiNodeF c (8 * ℓ) = σ'.restrict off hoff)
    (hhead : ∃ (q : Q) (heads : Fin k → Fin (8 * ℓ)),
      ∀ j, (multiNodeI c (8 * ℓ) (heads j) j).2 = some q)
    (hchild : MultiValid (multiNodeI c (8 * ℓ)) →
      MultiIsNthSuccessor M ℓ (multiNodeI c (8 * ℓ)) (multiNodeM c (8 * ℓ)) ∧
        MultiIsNthSuccessor M ℓ (multiNodeM c (8 * ℓ)) (multiNodeF c (8 * ℓ)))
    (hout : ∀ (i : Fin (8 * (2 * ℓ))) (j : Fin k),
      ((i : ℕ) < off j ∨ off j + 8 * ℓ ≤ (i : ℕ)) → σ' i j = σ i j) :
    MultiIsNthSuccessor M (2 * ℓ) σ σ' := by
  obtain ⟨q, childHeads, hchildHead⟩ := hhead
  let fullHeads : Fin k → Fin (8 * (2 * ℓ)) := fun j =>
    ⟨off j + (childHeads j : ℕ), by have hj := hoff j; omega⟩
  have hfullHead : ∀ j, (σ (fullHeads j) j).2 = some q := by
    intro j
    have hj := hchildHead j
    rw [hI] at hj
    simpa [MultiTMConfig.restrict, fullHeads] using hj
  have hfullEq : fullHeads = MultiValid.heads hvalid :=
    MultiValid.eq_heads_of_witness hvalid hfullHead
  have hlo : ∀ j, off j ≤ (MultiValid.heads hvalid j : ℕ) := by
    intro j
    have hj := congrArg (fun f => (f j : ℕ)) hfullEq
    dsimp [fullHeads] at hj
    omega
  have hhi : ∀ j, (MultiValid.heads hvalid j : ℕ) < off j + 8 * ℓ := by
    intro j
    have hj := congrArg (fun f => (f j : ℕ)) hfullEq
    dsimp [fullHeads] at hj
    omega
  have hchildValid : MultiValid (multiNodeI c (8 * ℓ)) := by
    rw [hI]
    exact MultiValid.restrict_valid hvalid off hoff hlo hhi
  obtain ⟨hleg1, hleg2⟩ := hchild hchildValid
  have hcomp' : MultiIsNthSuccessor M (ℓ + ℓ)
      (multiNodeI c (8 * ℓ)) (multiNodeF c (8 * ℓ)) :=
    (multiIsNthSuccessor_add M ℓ ℓ _ _).mpr
      ⟨multiNodeM c (8 * ℓ), hleg1, hleg2⟩
  have hcomp : MultiIsNthSuccessor M (2 * ℓ)
      (multiNodeI c (8 * ℓ)) (multiNodeF c (8 * ℓ)) := by
    simpa [two_mul] using hcomp'
  rw [hI, hF] at hcomp
  have hnohead : ∀ (i : Fin (8 * (2 * ℓ))) (j : Fin k),
      ((i : ℕ) < off j ∨ off j + 8 * ℓ ≤ (i : ℕ)) → (σ i j).2 = none := by
    intro i j hi
    apply (MultiValid.spec hvalid).2 j i
    intro hsame
    have hactual := congrArg (fun f => (f j : ℕ)) hfullEq
    have hsame' := congrArg Fin.val hsame
    dsimp [fullHeads] at hactual
    rcases hi with hi | hi <;> omega
  exact multiIsNthSuccessor_unrestrict M off hoff
    (2 * ℓ) σ σ' hnohead hout hcomp

private lemma multiFinFiveOffLe {ℓ : ℕ} (h : Fin 5) :
    h.val * (2 * ℓ) + 8 * ℓ ≤ 8 * (2 * ℓ) := by
  have h5 : h.val ≤ 4 := by omega
  have hoff : h.val * (2 * ℓ) ≤ 8 * ℓ := by
    calc
      h.val * (2 * ℓ) ≤ 4 * (2 * ℓ) := Nat.mul_le_mul_right _ h5
      _ = 8 * ℓ := by ring
  omega

lemma multiLayerSteps_of_stepCons {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) {Li Li1 : ℕ → ℕ → MultiConfigTriple Γ Q k}
    {Hi : ℕ → Fin k → Fin 5 × Fin 5} {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (hcons : MultiStepCons Li Li1 Hi n ℓ)
    (hhead : MultiLayerHead Li1 (2 * n) ℓ)
    (hsteps : MultiLayerSteps M Li1 (2 * n) ℓ) :
    MultiLayerSteps M Li n (2 * ℓ) := by
  intro j hj hvalid
  have h2 : 0 < 2 * ℓ := by omega
  let off0 : Fin k → ℕ := fun track => (Hi j track).1.val * (2 * ℓ)
  let off1 : Fin k → ℕ := fun track => (Hi j track).2.val * (2 * ℓ)
  have hoff0 : ∀ track, off0 track + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro track
    exact multiFinFiveOffLe (ℓ := ℓ) (Hi j track).1
  have hoff1 : ∀ track, off1 track + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro track
    exact multiFinFiveOffLe (ℓ := ℓ) (Hi j track).2
  have hI0 : multiNodeI (Li1 (2 * j)) (8 * ℓ) =
      (multiNodeI (Li j) (8 * (2 * ℓ))).restrict off0 hoff0 := by
    funext r track
    have hr : r.val < 4 * (2 * ℓ) := by omega
    have hpsi := (hcons.1 j hj r.val hr).1
    change
      (Li1 (2 * j) r.val).I =
          (fun s => (Li j (r.val + (Hi j s).1.val * (2 * ℓ))).I s) ∧
        (Li1 (2 * j) r.val).F =
          (fun s => (Li j (r.val + (Hi j s).1.val * (2 * ℓ))).M s) at hpsi
    have hcell := congrFun hpsi.1 track
    change (Li1 (2 * j) r.val).I track = _
    simpa [multiNodeI, MultiTMConfig.restrict, off0, Nat.add_comm] using hcell
  have hF0 : multiNodeF (Li1 (2 * j)) (8 * ℓ) =
      (multiNodeM (Li j) (8 * (2 * ℓ))).restrict off0 hoff0 := by
    funext r track
    have hr : r.val < 4 * (2 * ℓ) := by omega
    have hpsi := (hcons.1 j hj r.val hr).1
    change
      (Li1 (2 * j) r.val).I =
          (fun s => (Li j (r.val + (Hi j s).1.val * (2 * ℓ))).I s) ∧
        (Li1 (2 * j) r.val).F =
          (fun s => (Li j (r.val + (Hi j s).1.val * (2 * ℓ))).M s) at hpsi
    have hcell := congrFun hpsi.2 track
    change (Li1 (2 * j) r.val).F track = _
    simpa [multiNodeM, MultiTMConfig.restrict, off0, Nat.add_comm] using hcell
  have hout0 : ∀ (i : Fin (8 * (2 * ℓ))) (track : Fin k),
      ((i : ℕ) < off0 track ∨ off0 track + 8 * ℓ ≤ (i : ℕ)) →
        multiNodeM (Li j) (8 * (2 * ℓ)) i track =
          multiNodeI (Li j) (8 * (2 * ℓ)) i track := by
    intro i track hi
    have hpsi2 := hcons.2 j hj i.val i.isLt
    change
      (∀ s, i.val / (2 * ℓ) < (Hi j s).1.val ∨
          (Hi j s).1.val + 4 ≤ i.val / (2 * ℓ) →
          (Li j i.val).M s = (Li j i.val).I s) ∧
        (∀ s, i.val / (2 * ℓ) < (Hi j s).2.val ∨
          (Hi j s).2.val + 4 ≤ i.val / (2 * ℓ) →
          (Li j i.val).F s = (Li j i.val).M s) at hpsi2
    exact hpsi2.1 track (by
      rcases hi with hi | hi
      · exact Or.inl ((Nat.div_lt_iff_lt_mul h2).mpr hi)
      · exact Or.inr (by
          apply (Nat.le_div_iff_mul_le h2).mpr
          dsimp [off0] at hi
          have hring : ((Hi j track).1.val + 4) * (2 * ℓ) =
              (Hi j track).1.val * (2 * ℓ) + 8 * ℓ := by ring
          omega))
  have hleg1 : MultiIsNthSuccessor M (2 * ℓ)
      (multiNodeI (Li j) (8 * (2 * ℓ)))
      (multiNodeM (Li j) (8 * (2 * ℓ))) :=
    multiIsNthSuccessor_of_child off0 hoff0 hvalid hI0 hF0
      (hhead (2 * j) (by omega))
      (hsteps (2 * j) (by omega)) hout0
  obtain ⟨hvM, _, _⟩ := multiIsNthSuccessor_locality M hleg1 hvalid
  have hI1 : multiNodeI (Li1 (2 * j + 1)) (8 * ℓ) =
      (multiNodeM (Li j) (8 * (2 * ℓ))).restrict off1 hoff1 := by
    funext r track
    have hr : r.val < 4 * (2 * ℓ) := by omega
    have hpsi := (hcons.1 j hj r.val hr).2
    change
      (Li1 (2 * j + 1) r.val).I =
          (fun s => (Li j (r.val + (Hi j s).2.val * (2 * ℓ))).M s) ∧
        (Li1 (2 * j + 1) r.val).F =
          (fun s => (Li j (r.val + (Hi j s).2.val * (2 * ℓ))).F s) at hpsi
    have hcell := congrFun hpsi.1 track
    change (Li1 (2 * j + 1) r.val).I track = _
    simpa [multiNodeM, MultiTMConfig.restrict, off1, Nat.add_comm] using hcell
  have hF1 : multiNodeF (Li1 (2 * j + 1)) (8 * ℓ) =
      (multiNodeF (Li j) (8 * (2 * ℓ))).restrict off1 hoff1 := by
    funext r track
    have hr : r.val < 4 * (2 * ℓ) := by omega
    have hpsi := (hcons.1 j hj r.val hr).2
    change
      (Li1 (2 * j + 1) r.val).I =
          (fun s => (Li j (r.val + (Hi j s).2.val * (2 * ℓ))).M s) ∧
        (Li1 (2 * j + 1) r.val).F =
          (fun s => (Li j (r.val + (Hi j s).2.val * (2 * ℓ))).F s) at hpsi
    have hcell := congrFun hpsi.2 track
    change (Li1 (2 * j + 1) r.val).F track = _
    simpa [multiNodeF, MultiTMConfig.restrict, off1, Nat.add_comm] using hcell
  have hout1 : ∀ (i : Fin (8 * (2 * ℓ))) (track : Fin k),
      ((i : ℕ) < off1 track ∨ off1 track + 8 * ℓ ≤ (i : ℕ)) →
        multiNodeF (Li j) (8 * (2 * ℓ)) i track =
          multiNodeM (Li j) (8 * (2 * ℓ)) i track := by
    intro i track hi
    have hpsi2 := hcons.2 j hj i.val i.isLt
    change
      (∀ s, i.val / (2 * ℓ) < (Hi j s).1.val ∨
          (Hi j s).1.val + 4 ≤ i.val / (2 * ℓ) →
          (Li j i.val).M s = (Li j i.val).I s) ∧
        (∀ s, i.val / (2 * ℓ) < (Hi j s).2.val ∨
          (Hi j s).2.val + 4 ≤ i.val / (2 * ℓ) →
          (Li j i.val).F s = (Li j i.val).M s) at hpsi2
    exact hpsi2.2 track (by
      rcases hi with hi | hi
      · exact Or.inl ((Nat.div_lt_iff_lt_mul h2).mpr hi)
      · exact Or.inr (by
          apply (Nat.le_div_iff_mul_le h2).mpr
          dsimp [off1] at hi
          have hring : ((Hi j track).2.val + 4) * (2 * ℓ) =
              (Hi j track).2.val * (2 * ℓ) + 8 * ℓ := by ring
          omega))
  have hleg2 : MultiIsNthSuccessor M (2 * ℓ)
      (multiNodeM (Li j) (8 * (2 * ℓ)))
      (multiNodeF (Li j) (8 * (2 * ℓ))) :=
    multiIsNthSuccessor_of_child off1 hoff1 hvM hI1 hF1
      (hhead (2 * j + 1) (by omega))
      (hsteps (2 * j + 1) (by omega)) hout1
  exact ⟨hleg1, hleg2⟩

/-! ## Reading the recursive CSP backwards -/

lemma multiStepCons_of_csp {Q : Type*} {k : ℕ} {t : ℕ}
    {𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k}
    {ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5}
    (h5 : MultiCSPRecursive multiPsi0 multiPsi1 t 𝕋 ℍ)
    (h6 : MultiCSPUnchanged multiPsi2 t 𝕋 ℍ) {i d : ℕ}
    (hi : i < t) (hd : t - i = d + 1) :
    MultiStepCons (𝕋 i) (𝕋 (i + 1)) (ℍ i) (2 ^ i) (2 ^ d) := by
  have hpow : (2 : ℕ) ^ (t - i) = 2 * 2 ^ d := by
    rw [hd]
    ring
  constructor
  · intro j hj r hr
    have hres := h5 i hi j hj r (by rw [hpow]; exact hr)
    rw [hpow] at hres
    exact hres
  · intro j hj r hr
    have hres := h6 i hi j hj r (by rw [hpow]; exact hr)
    rw [hpow] at hres
    exact hres

lemma multiCspSatisfies_layer_invariants {Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine TapeAlphabet Q k) {t : ℕ}
    {𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k}
    {ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5}
    (h5 : MultiCSPRecursive multiPsi0 multiPsi1 t 𝕋 ℍ)
    (h6 : MultiCSPUnchanged multiPsi2 t 𝕋 ℍ)
    (h7 : MultiCSPLeaves (multiPsi3 M) t 𝕋) :
    ∀ d ≤ t, MultiLayerHead (𝕋 (t - d)) (2 ^ (t - d)) (2 ^ d) ∧
      MultiLayerSteps M (𝕋 (t - d)) (2 ^ (t - d)) (2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, pow_zero]
    refine ⟨?_, ?_⟩
    · intro j hj
      have hleaf := h7 j hj
      change MultiGood M 1
        (multiNodeI (𝕋 t j) 8)
        (multiNodeM (𝕋 t j) 8)
        (multiNodeF (𝕋 t j) 8) at hleaf
      obtain ⟨hv, -⟩ := hleaf.1
      refine ⟨MultiValid.state hv, MultiValid.heads hv, ?_⟩
      intro track
      simpa [multiNodeI] using (MultiValid.spec hv).1 track
    · intro j hj _
      have hleaf := h7 j hj
      change MultiGood M 1
        (multiNodeI (𝕋 t j) 8)
        (multiNodeM (𝕋 t j) 8)
        (multiNodeF (𝕋 t j) 8) at hleaf
      exact ⟨hleaf.2.1, hleaf.2.2⟩
  | succ d ih =>
    intro hle
    have hi : t - (d + 1) < t := by omega
    have hid : t - d = t - (d + 1) + 1 := by omega
    obtain ⟨hh, hs⟩ := ih (by omega)
    rw [hid, show (2 : ℕ) ^ (t - (d + 1) + 1) =
      2 * 2 ^ (t - (d + 1)) from by ring] at hh hs
    have hcons := multiStepCons_of_csp h5 h6 hi
      (by omega : t - (t - (d + 1)) = d + 1)
    rw [show (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d from by ring]
    exact ⟨multiLayerHead_of_stepCons hcons hh,
      multiLayerSteps_of_stepCons M (Nat.two_pow_pos d) hcons hh hs⟩

/-- The reverse direction of the multi-tape Lemma 4.6: a satisfying assignment of the CSP gives
an accepting computation. -/
theorem multiCspSatisfies_to_accepts {Q : Type*} {k : ℕ} [NeZero k]
    (Mach : MultiBHMachine Q k) (t K : ℕ) (y : Fin K → Bool)
    {𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k}
    {ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5}
    (hcsp : MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
      Mach K y t 𝕋 ℍ) :
    Mach.Accepts K y t := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := hcsp
  have hinv := multiCspSatisfies_layer_invariants Mach.M h5 h6 h7 t (le_refl t)
  rw [Nat.sub_self, pow_zero] at hinv
  have hroot : multiNodeI (𝕋 0 0) (8 * 2 ^ t) =
      multiInitialConfig k K y Mach.qStart t := by
    funext r track
    exact congrFun (h3 r) track
  have hvalid : MultiValid (multiNodeI (𝕋 0 0) (8 * 2 ^ t)) := by
    rw [hroot]
    exact multiValid_initialConfig k K y Mach.qStart t
  obtain ⟨hleg1, hleg2⟩ := hinv.2 0 Nat.one_pos hvalid
  rw [hroot] at hleg1
  have hvalidI : MultiValid (multiInitialConfig k K y Mach.qStart t) :=
    multiValid_initialConfig k K y Mach.qStart t
  obtain ⟨hvalidM, -, -⟩ :=
    multiIsNthSuccessor_locality Mach.M hleg1 hvalidI
  obtain ⟨hvalidF, -, -⟩ :=
    multiIsNthSuccessor_locality Mach.M hleg2 hvalidM
  refine ⟨multiNodeM (𝕋 0 0) (8 * 2 ^ t),
    multiNodeF (𝕋 0 0) (8 * 2 ^ t), ?_, ?_⟩
  · exact ⟨multiSafe_initialConfig k K y Mach.qStart t, hleg1, hleg2⟩
  · refine ⟨hvalidF, ?_⟩
    intro j
    have hh := (MultiValid.spec hvalidF).1 j
    have hl := h4 (MultiValid.heads hvalidF j) j
    rcases hl with hnone | hacc
    · change (multiNodeF (𝕋 0 0) (8 * 2 ^ t)
        (MultiValid.heads hvalidF j) j).2 = none at hnone
      rw [hh] at hnone
      cases hnone
    · change (multiNodeF (𝕋 0 0) (8 * 2 ^ t)
        (MultiValid.heads hvalidF j) j).2 = some Mach.qAccept at hacc
      exact hacc

/-- **Lemma 4.6, multi-tape form**: `Mach` accepts `y` within the `8·2^t`-cell window if and only
if the recursive CSP built from `ψ_0, …, ψ_3` is satisfiable. -/
theorem multiAccepts_iff_multiCspSatisfies {Q : Type*} {k : ℕ} [NeZero k]
    (Mach : MultiBHMachine Q k) (t K : ℕ) (y : Fin K → Bool) :
    Mach.Accepts K y t ↔
      ∃ (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
        (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5),
        MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
          Mach K y t 𝕋 ℍ :=
  ⟨accepts_to_multiCspSatisfies Mach t K y,
    fun ⟨_, _, h⟩ => multiCspSatisfies_to_accepts Mach t K y h⟩

end
end
end PCP.BGHSV05
