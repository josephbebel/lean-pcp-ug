import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import PCP.BenSassonSudan.Theorem9.CnfLayout

/-!
# The Beneš looping decomposition

The routing step of Theorem 9 of Ben-Sasson–Sudan (`PCP.BenSassonSudan.Routing.Benes`) uses the
rearrangeability of the shuffle-exchange network. Its proof rests on the *looping decomposition*
of Beneš: for a fixed bit `j`, every permutation `σ` of the `k`-bit words factors as
`σ = A * ρ * B`, where `A` and `B` change no coordinate other than `j` (the input and output
switches of the network) and `ρ` preserves coordinate `j` (the two half-size subnetworks)
(`exists_benes_split`). Iterating the split shows that every permutation of the cube is a
product of switch columns in the Beneš order of the coordinates
(`columnsProduct_descendingCoords`).

The combinatorial content is a two-colouring of the graph whose edges are the input pairs
`{x, x ⊕ eⱼ}` and the pulled-back output pairs `{x, σ⁻¹ (σ x ⊕ eⱼ)}`. Both edge sets are
fixed-point-free involutions, so the graph is a disjoint union of even cycles. Rather than argue
with cycles, we observe that the orbits of `γ = α ∘ β` are permuted by `α` *without fixed
points*, and colour orbits instead of vertices; the fixed-point freeness is the parity argument
that makes the cycles even.

The two-colouring is stated for an arbitrary finite type.
-/

namespace PCP.BenSassonSudan
section

/-! ## Two-colouring the union of two fixed-point-free involutions -/

section Involutions

variable {X : Type*}

variable (α β : Equiv.Perm X)

theorem mul_involutive_eq (hα2 : ∀ x, α (α x) = x) : α * α = 1 := by
  ext x; simpa using hα2 x

/-- `α` conjugates `γ = α * β` to its inverse; this is what makes the two
involutions act dihedrally on each component. -/
theorem conj_gamma (hα2 : ∀ x, α (α x) = x) (hβ2 : ∀ x, β (β x) = x) :
    α * (α * β) * α⁻¹ = (α * β)⁻¹ := by
  have hα : α * α = 1 := mul_involutive_eq α hα2
  have hβ : β * β = 1 := mul_involutive_eq β hβ2
  have hαinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hα
  have hβinv : β⁻¹ = β := inv_eq_of_mul_eq_one_right hβ
  rw [mul_inv_rev, hαinv, hβinv]
  calc α * (α * β) * α = (α * α) * β * α := by group
    _ = β * α := by rw [hα, one_mul]

/-- The conjugation identity, in the form used on elements and all integer
powers. -/
theorem alpha_zpow_apply (hα2 : ∀ x, α (α x) = x) (hβ2 : ∀ x, β (β x) = x)
    (n : ℤ) (x : X) : α (((α * β) ^ n) x) = (((α * β) ^ (-n))) (α x) := by
  have hconj : α * (α * β) * α⁻¹ = (α * β)⁻¹ := conj_gamma α β hα2 hβ2
  have h : α * (α * β) ^ n * α⁻¹ = ((α * β) ^ (-n)) := by
    have hmap := map_zpow (MulAut.conj α) (α * β) n
    simp only [MulAut.conj_apply] at hmap
    rw [hmap, hconj, inv_zpow, ← zpow_neg]
  have hx := congrArg (fun f : Equiv.Perm X => f (α x)) h
  simpa [Equiv.Perm.mul_apply] using hx

theorem gamma_succ_apply (n : ℤ) (x : X) :
    ((α * β) ^ (n + 1)) x = (α * β) (((α * β) ^ n) x) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Key parity fact: `α` moves every `γ`-orbit off itself.  If it fixed one,
then either `α` or `β = α * γ` would have a fixed point on that orbit: the
integer `n` with `γ ^ n x = α x` is either even, and then `γ ^ (n / 2) x` is
fixed by `α`, or odd, and then it is fixed by `β`. -/
theorem alpha_orbit_ne (hα2 : ∀ x, α (α x) = x) (hβ2 : ∀ x, β (β x) = x)
    (hα : ∀ x, α x ≠ x) (hβ : ∀ x, β x ≠ x) (x : X) (n : ℤ)
    (hn : ((α * β) ^ n) x = α x) : False := by
  have hαβ : ∀ y, β y = α (((α * β)) y) := by
    intro y
    simp only [Equiv.Perm.mul_apply]
    rw [hα2]
  rcases Int.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `n = j + j`: the point `γ ^ j x` is fixed by `α`.
    have hexp : -j + n = j := by omega
    refine hα (((α * β) ^ j) x) ?_
    rw [alpha_zpow_apply α β hα2 hβ2 j x, ← hn, ← Equiv.Perm.mul_apply,
      ← zpow_add, hexp]
  · -- `n = 2 * j + 1`: the point `γ ^ j x` is fixed by `β`.
    have hexp : -(j + 1) + n = j := by omega
    refine hβ (((α * β) ^ j) x) ?_
    rw [hαβ, ← gamma_succ_apply, alpha_zpow_apply α β hα2 hβ2 (j + 1) x, ← hn,
      ← Equiv.Perm.mul_apply, ← zpow_add, hexp]

/-- The points reached by the first `card X` forward iterates of `γ` from `x`. -/
def boundedOrbitCarrier [Fintype X] [DecidableEq X]
    (γ : Equiv.Perm X) (x : X) : Finset X :=
  ((List.range (Fintype.card X)).map (fun n => (γ ^ n) x)).toFinset

theorem mem_boundedOrbitCarrier_iff_sameCycle [Fintype X] [DecidableEq X]
    (γ : Equiv.Perm X) (x y : X) :
    y ∈ boundedOrbitCarrier γ x ↔ γ.SameCycle x y := by
  constructor
  · intro hy
    simp only [boundedOrbitCarrier, List.mem_toFinset, List.mem_map, List.mem_range] at hy
    obtain ⟨n, hn, hny⟩ := hy
    exact ⟨(n : ℤ), by simpa using hny⟩
  · intro hy
    by_cases hx : x ∈ γ.support
    · obtain ⟨i, hi, hiy⟩ := hy.exists_pow_eq_of_mem_support hx
      have hcycle : (γ.cycleOf x).support.card ≤ Fintype.card X :=
        calc
          (γ.cycleOf x).support.card ≤ γ.support.card :=
            Finset.card_le_card (Equiv.Perm.support_cycleOf_le γ x)
          _ ≤ Fintype.card X := Finset.card_le_univ _
      simp only [boundedOrbitCarrier, List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨i, lt_of_lt_of_le hi hcycle, hiy⟩
    · have hfix : γ x = x := by
        by_contra h
        exact hx ((Equiv.Perm.mem_support).2 h)
      obtain ⟨n, hny⟩ := hy
      have hp : (γ ^ n) x = x :=
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix n
      have hyx : y = x := by rw [← hp, hny]
      have hcard : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
      simp only [boundedOrbitCarrier, List.mem_toFinset, List.mem_map, List.mem_range]
      refine ⟨0, hcard, ?_⟩
      simp [hyx]

/-- The least value of `rank` on the bounded forward orbit of `x` under `γ`. -/
def boundedOrbitRank [Fintype X] [DecidableEq X]
    (rank : X → ℕ) (γ : Equiv.Perm X) (x : X) : ℕ :=
  let s := (boundedOrbitCarrier γ x).image rank
  s.min' ⟨rank x, Finset.mem_image.mpr
    ⟨x, (mem_boundedOrbitCarrier_iff_sameCycle γ x x).2 Equiv.Perm.SameCycle.rfl, rfl⟩⟩

theorem boundedOrbitCarrier_eq_of_sameCycle [Fintype X] [DecidableEq X]
    (γ : Equiv.Perm X) {x y : X} (h : γ.SameCycle x y) :
    boundedOrbitCarrier γ x = boundedOrbitCarrier γ y := by
  ext z
  rw [mem_boundedOrbitCarrier_iff_sameCycle, mem_boundedOrbitCarrier_iff_sameCycle]
  constructor
  · intro hz
    exact h.symm.trans hz
  · intro hz
    exact h.trans hz

/-- Equal orbit minima characterize membership in the same `γ`-orbit, when
the point rank is injective. -/
theorem boundedOrbitRank_eq_iff_sameCycle [Fintype X] [DecidableEq X]
    (rank : X → ℕ) (hrank : Function.Injective rank)
    (γ : Equiv.Perm X) (x y : X) :
    boundedOrbitRank rank γ x = boundedOrbitRank rank γ y ↔ γ.SameCycle x y := by
  constructor
  · intro hr
    have hmx : boundedOrbitRank rank γ x ∈ (boundedOrbitCarrier γ x).image rank := by
      unfold boundedOrbitRank
      exact Finset.min'_mem _ _
    have hmy : boundedOrbitRank rank γ y ∈ (boundedOrbitCarrier γ y).image rank := by
      unfold boundedOrbitRank
      exact Finset.min'_mem _ _
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hmx
    obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp hmy
    have hab : a = b := hrank (hea.trans (hr.trans heb.symm))
    have hxa : γ.SameCycle x a := (mem_boundedOrbitCarrier_iff_sameCycle γ x a).mp ha
    have hyb : γ.SameCycle y b := (mem_boundedOrbitCarrier_iff_sameCycle γ y b).mp hb
    exact hxa.trans (hab ▸ hyb.symm)
  · intro h
    unfold boundedOrbitRank
    have hs : (boundedOrbitCarrier γ x).image rank =
        (boundedOrbitCarrier γ y).image rank := by
      rw [boundedOrbitCarrier_eq_of_sameCycle γ h]
    simp only [hs]

theorem decide_lt_ne_decide_lt {a b : ℕ} (hab : a ≠ b) :
    decide (a < b) ≠ decide (b < a) := by
  by_cases h : a < b
  · have h' : ¬ b < a := by omega
    simp [h, h']
  · have h' : b < a := by omega
    simp [h, h']

/-- The two-colouring of `x`: `true` when the `γ`-orbit of `x` has a smaller least rank than the
`γ`-orbit of `α x`. It is computable from `rank`. -/
def boundedOrbitColor [Fintype X] [DecidableEq X]
    (rank : X → ℕ) (γ : Equiv.Perm X) (α : Equiv.Perm X) (x : X) : Bool :=
  decide (boundedOrbitRank rank γ x < boundedOrbitRank rank γ (α x))

/-- **Two-colouring lemma.** For fixed-point-free involutions `α`, `β` and an injective `rank`,
the orbit-minimum colouring `boundedOrbitColor` gives `x` a different colour from `α x` and from
`β x`, for every `x`. -/
theorem boundedOrbitColor_separates [Fintype X] [DecidableEq X]
    (rank : X → ℕ) (hrank : Function.Injective rank)
    (hα2 : ∀ x, α (α x) = x) (hβ2 : ∀ x, β (β x) = x)
    (hα : ∀ x, α x ≠ x) (hβ : ∀ x, β x ≠ x) :
    (∀ x, boundedOrbitColor rank (α * β) α (α x) ≠
      boundedOrbitColor rank (α * β) α x) ∧
    (∀ x, boundedOrbitColor rank (α * β) α (β x) ≠
      boundedOrbitColor rank (α * β) α x) := by
  let γ : Equiv.Perm X := α * β
  have hstep : ∀ x y, γ.SameCycle x y → γ.SameCycle (α x) (α y) := by
    intro x y hxy
    obtain ⟨n, hn⟩ := hxy
    exact ⟨-n, by rw [← hn]; exact (alpha_zpow_apply α β hα2 hβ2 n x).symm⟩
  have hsep : ∀ x, boundedOrbitRank rank γ x ≠ boundedOrbitRank rank γ (α x) := by
    intro x heq
    obtain ⟨n, hn⟩ :=
      (boundedOrbitRank_eq_iff_sameCycle rank hrank γ x (α x)).mp heq
    exact alpha_orbit_ne α β hα2 hβ2 hα hβ x n hn
  constructor
  · intro x
    have hflip := decide_lt_ne_decide_lt (hsep x)
    change decide (boundedOrbitRank rank γ (α x) <
      boundedOrbitRank rank γ (α (α x))) ≠
      decide (boundedOrbitRank rank γ x < boundedOrbitRank rank γ (α x))
    rw [hα2 x]
    exact hflip.symm
  · intro x
    have h1 : γ.SameCycle x (γ x) := ⟨1, by simp [γ]⟩
    have hαβ : α (γ x) = β x := by
      change α (α (β x)) = β x
      rw [hα2]
    have hαγ : α (β x) = γ x := by rfl
    have hβrank : boundedOrbitRank rank γ (β x) = boundedOrbitRank rank γ (α x) := by
      rw [← hαβ]
      exact ((boundedOrbitRank_eq_iff_sameCycle rank hrank γ _ _).mpr
        (hstep x (γ x) h1)).symm
    have hαγrank : boundedOrbitRank rank γ (α (β x)) = boundedOrbitRank rank γ x := by
      rw [hαγ]
      exact ((boundedOrbitRank_eq_iff_sameCycle rank hrank γ _ _).mpr h1).symm
    have hflip := decide_lt_ne_decide_lt (hsep x)
    change decide (boundedOrbitRank rank γ (β x) <
      boundedOrbitRank rank γ (α (β x))) ≠ _
    rw [hβrank, hαγrank]
    exact hflip.symm

end Involutions

/-! ## The looping decomposition on the Boolean cube -/

section Cube

variable {k : ℕ}

/-! ### Switch columns -/

theorem flipCoord_invol (j : Fin k) :
    Function.Involutive (fun x : Fin k → Bool => Function.update x j (!x j)) := by
  intro x
  simp only [Function.update_self, Function.update_idem, Bool.not_not]
  exact Function.update_eq_self j x

/-- Toggling one coordinate of a Boolean word. -/
def flipCoord (j : Fin k) : Equiv.Perm (Fin k → Bool) :=
  Function.Involutive.toPerm _ (flipCoord_invol j)

@[simp] theorem flipCoord_apply (j : Fin k) (x : Fin k → Bool) :
    flipCoord j x = Function.update x j (!x j) := rfl

@[simp] theorem flipCoord_self (j : Fin k) (x : Fin k → Bool) :
    flipCoord j x j = !x j := by simp [Function.update_self]

theorem flipCoord_involutive (j : Fin k) (x : Fin k → Bool) :
    flipCoord j (flipCoord j x) = x := flipCoord_invol j x

theorem flipCoord_ne (j : Fin k) (x : Fin k → Bool) : flipCoord j x ≠ x := by
  intro h
  have hj := congrFun h j
  rw [flipCoord_self] at hj
  cases hx : x j <;> simp [hx] at hj

/-- A permutation that changes no coordinate other than `j`: one column of
switches of the Beneš network. -/
def ChangesOnly (j : Fin k) (f : Equiv.Perm (Fin k → Bool)) : Prop :=
  ∀ x, ∀ i, i ≠ j → f x i = x i

/-- A colouring separating the two elements of every pair `{x, x ⊕ eⱼ}` turns
each pair into a switch: send `x` to the word with `j`-th coordinate `c x`. -/
theorem switchColumn_invol (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) :
    Function.Involutive (fun x : Fin k → Bool => Function.update x j (c x)) := by
  intro x
  by_cases h : c x = x j
  · have hy : Function.update x j (c x) = x := by
      rw [h]; exact Function.update_eq_self j x
    simp only [hy]
  · have hy : Function.update x j (c x) = flipCoord j x := by
      rw [flipCoord_apply]
      congr 1
      cases hxj : x j <;> cases hcx : c x <;> simp_all
    have hcy : c (Function.update x j (c x)) = x j := by
      rw [hy]
      have hcflip := hc x
      cases hxj : x j <;> cases hcx : c x <;>
        cases hcf : c (flipCoord j x) <;> simp_all
    simp only [hcy]
    rw [hy, flipCoord_apply, Function.update_idem]
    exact Function.update_eq_self j x

/-- The column of switches determined by such a colouring. -/
def switchColumn (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) : Equiv.Perm (Fin k → Bool) :=
  Function.Involutive.toPerm _ (switchColumn_invol j c hc)

@[simp] theorem switchColumn_apply (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) (x : Fin k → Bool) :
    switchColumn j c hc x = Function.update x j (c x) := rfl

theorem switchColumn_changesOnly (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) : ChangesOnly j (switchColumn j c hc) := by
  intro x i hi
  rw [switchColumn_apply]
  exact Function.update_of_ne hi _ _

theorem switchColumn_coord (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) (x : Fin k → Bool) :
    switchColumn j c hc x j = c x := by
  rw [switchColumn_apply, Function.update_self]

theorem switchColumn_involutive (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) (x : Fin k → Bool) :
    switchColumn j c hc (switchColumn j c hc x) = x :=
  switchColumn_invol j c hc x

theorem switchColumn_mul_self (j : Fin k) (c : (Fin k → Bool) → Bool)
    (hc : ∀ x, c (flipCoord j x) ≠ c x) :
    switchColumn j c hc * switchColumn j c hc = 1 :=
  Equiv.ext (fun x => switchColumn_involutive j c hc x)

/-! ### The decomposition -/

/-- **Beneš looping decomposition.**  For every coordinate `j`, every
permutation of the Boolean cube factors as an input column of switches on `j`, a
permutation preserving coordinate `j` (the two half-size subnetworks), and an
output column of switches on `j`. -/
theorem exists_benes_split (j : Fin k) (σ : Equiv.Perm (Fin k → Bool)) :
    ∃ A B ρ : Equiv.Perm (Fin k → Bool),
      ChangesOnly j A ∧ ChangesOnly j B ∧ (∀ x, ρ x j = x j) ∧
      σ = A * ρ * B := by
  classical
  -- The two fixed-point-free involutions: the input pairs, and the output
  -- pairs pulled back through `σ`.
  set β : Equiv.Perm (Fin k → Bool) := σ⁻¹ * flipCoord j * σ with hβdef
  have hβapply : ∀ x, β x = σ⁻¹ (flipCoord j (σ x)) := fun x => rfl
  have hβ2 : ∀ x, β (β x) = x := by
    intro x
    rw [hβapply, hβapply]
    simp
  have hβne : ∀ x, β x ≠ x := by
    intro x hx
    rw [hβapply] at hx
    exact flipCoord_ne j (σ x) (Equiv.Perm.inv_eq_iff_eq.mp hx)
  let c := boundedOrbitColor (wnum (k := k)) (flipCoord j * β) (flipCoord j)
  have hc := boundedOrbitColor_separates (flipCoord j) β
    (wnum (k := k)) (wnum_injective (k := k))
    (flipCoord_involutive j) hβ2 (flipCoord_ne j) hβne
  have hcα : ∀ x, c (flipCoord j x) ≠ c x := by
    simpa [c] using hc.1
  have hcβ : ∀ x, c (β x) ≠ c x := by
    simpa [c] using hc.2
  -- The output colouring: transport `c` through `σ`.
  set d : (Fin k → Bool) → Bool := fun y => c (σ⁻¹ y) with hd
  have hdflip : ∀ y, d (flipCoord j y) ≠ d y := by
    intro y
    have h := hcβ (σ⁻¹ y)
    rw [hβapply] at h
    simp only [hd]
    simpa using h
  refine ⟨switchColumn j d hdflip, switchColumn j c hcα,
    switchColumn j d hdflip * σ * switchColumn j c hcα,
    switchColumn_changesOnly _ _ _, switchColumn_changesOnly _ _ _, ?_, ?_⟩
  · intro z
    have hz : (switchColumn j d hdflip * σ * switchColumn j c hcα) z j =
        c (switchColumn j c hcα z) := by
      simp only [Equiv.Perm.mul_apply]
      rw [switchColumn_coord j d hdflip, hd]
      simp
    rw [hz]
    conv_rhs => rw [← switchColumn_involutive j c hcα z]
    exact (switchColumn_coord j c hcα (switchColumn j c hcα z)).symm
  · have hAA := switchColumn_mul_self j d hdflip
    have hBB := switchColumn_mul_self j c hcα
    calc σ = (switchColumn j d hdflip * switchColumn j d hdflip) * σ *
          (switchColumn j c hcα * switchColumn j c hcα) := by
            rw [hAA, hBB, one_mul, mul_one]
      _ = switchColumn j d hdflip *
          (switchColumn j d hdflip * σ * switchColumn j c hcα) *
          switchColumn j c hcα := by group

/-! ### The Beneš order

Iterating the split on the coordinates `k-1, k-2, …, 0` writes an arbitrary
permutation as a product of `2k` switch columns whose coordinates read
`k-1, …, 1, 0, 0, 1, …, k-1`.  (The textbook count is `2k - 1`: the two
innermost columns are on the same coordinate and could be merged into one.  We
keep them separate so that the recursion is uniform.) -/

/-- `σ` is a product of switch columns on the coordinates listed in `l`, the
head of the list being the *last* column applied. -/
inductive ColumnsProduct : List (Fin k) → Equiv.Perm (Fin k → Bool) → Prop
  | nil : ColumnsProduct [] 1
  | cons {j : Fin k} {l : List (Fin k)} {f σ : Equiv.Perm (Fin k → Bool)} :
      ChangesOnly j f → ColumnsProduct l σ → ColumnsProduct (j :: l) (f * σ)

theorem ColumnsProduct.snoc {j : Fin k} {l : List (Fin k)}
    {f σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct l σ)
    (hf : ChangesOnly j f) : ColumnsProduct (l ++ [j]) (σ * f) := by
  induction h with
  | nil => simpa using ColumnsProduct.cons hf ColumnsProduct.nil
  | @cons i l' g τ hg _ ih =>
      have := ColumnsProduct.cons hg (ih)
      simpa [mul_assoc] using this

/-- `σ` moves no coordinate outside `free`. -/
def FreeOn (free : List (Fin k)) (σ : Equiv.Perm (Fin k → Bool)) : Prop :=
  ∀ x i, i ∉ free → σ x i = x i

/-- The coordinate order of the Beneš network on the free coordinates
`j₁ > j₂ > … > jᵣ`: down through them and back up. -/
def benesOrder : List (Fin k) → List (Fin k)
  | [] => []
  | j :: rest => j :: (benesOrder rest ++ [j])

/-- **The Beneš network is rearrangeable.**  A permutation moving only the
coordinates in `free` is a product of switch columns in the Beneš order of
`free`.  Specialized to all coordinates, this is
`columnsProduct_descendingCoords` below. -/
theorem columnsProduct_benesOrder :
    ∀ (free : List (Fin k)) (σ : Equiv.Perm (Fin k → Bool)), FreeOn free σ →
      ColumnsProduct (benesOrder free) σ := by
  intro free
  induction free with
  | nil =>
      intro σ hσ
      have : σ = 1 := Equiv.ext fun x => funext fun i => hσ x i (by simp)
      rw [this]
      exact ColumnsProduct.nil
  | cons j rest ih =>
      intro σ hσ
      obtain ⟨A, B, ρ, hA, hB, hρj, hsplit⟩ := exists_benes_split j σ
      have hfree : FreeOn rest ρ := by
        intro y i hi
        by_cases hij : i = j
        · subst hij; exact hρj y
        · have hnot : i ∉ j :: rest := by
            simp only [List.mem_cons, not_or]
            exact ⟨hij, hi⟩
          have hx := hσ (B.symm y) i hnot
          rw [hsplit] at hx
          simp only [Equiv.Perm.mul_apply] at hx
          rw [Equiv.apply_symm_apply, hA _ _ hij] at hx
          rw [hx, ← hB (B.symm y) i hij, Equiv.apply_symm_apply]
      have hcols := ColumnsProduct.cons hA ((ih ρ hfree).snoc hB)
      rw [hsplit, mul_assoc]
      exact hcols

/-- All coordinates, in descending order. -/
def descendingCoords (k : ℕ) : List (Fin k) := (List.finRange k).reverse

theorem mem_descendingCoords (i : Fin k) : i ∈ descendingCoords k := by
  simp [descendingCoords]

/-- **Every permutation of the Boolean cube is a Beneš network setting.** -/
theorem columnsProduct_descendingCoords (σ : Equiv.Perm (Fin k → Bool)) :
    ColumnsProduct (benesOrder (descendingCoords k)) σ :=
  columnsProduct_benesOrder _ σ
    (fun _ i hi => absurd (mem_descendingCoords i) hi)

end Cube

end
end PCP.BenSassonSudan
