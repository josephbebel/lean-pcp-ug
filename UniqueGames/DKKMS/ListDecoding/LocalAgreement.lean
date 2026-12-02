import UniqueGames.DKKMS.ListDecoding.KeyOne
import UniqueGames.DKKMS.AgreementTest.Assignment
import UniqueGames.DKKMS.AgreementTest.Occurrence

/-!
# The local agreement bound at the paper's own predicate

In the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, the
local agreement bound says that the agreement test confined to the zoom-out `W` succeeds with
constant probability.  `UniqueGames.DKKMS.localAgreement` proves it for an abstract property
`P i` of `ℓ`-spaces and an abstract agreement relation `A`.  This file instantiates both at what
the paper uses:

* `P i L` is "`F[L] = g_i|_L`": the table matches the petal's local function
  (`AgreesWith` below);
* `A` is the agreement test's own integrand, `agreeOn F L'' L₁ L₂`.

The implication `P i L₁ ∧ P i L₂ → A L'' L₁ L₂` (the reason the privatized events are agreement
events) is one application of `resLE_trans`: both tables restrict to `g_i|_{L''}`.

The conclusion is stated as the nested average that is `agrTOn F b W` by definitional
unfolding; it is written out here rather than named because `agrTOn` is defined in
`UniqueGames.DKKMS.AgreementTest.AgrOn`, which imports this file.

The file also defines the good event `goodEvent` (the union `⋁ᵢ (Sᵢ ∧ Pᵢ)` of the paper) and
records its mass and structure, and transfers the paper's occurrence hypothesis into the ambient
zoom-out (`le_avgOn_of_occurs`, `le_avgOn_of_occurs_sharp`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The two predicates -/

/-- "`F[L] = f|_L`", the paper's condition for `L` to witness the occurrence of `(f, U)`. -/
def AgreesWith (F : Assignment ell V) (U : Submodule F2 V) (f : LocalFun U)
    (L : GrVertex ell V) : Prop :=
  ∃ h : (L : Submodule F2 V) ≤ U, F L = resLE h f

omit [Finite V] [Module.Finite F2 V] in
theorem AgreesWith.le {F : Assignment ell V} {U : Submodule F2 V} {f : LocalFun U}
    {L : GrVertex ell V} (h : AgreesWith F U f L) : (L : Submodule F2 V) ≤ U :=
  h.1

/-- The two tables agree on `L''`.  On the flag this is exactly `agreeOn F L'' L₁ L₂ = 1`. -/
def AgreeAt (F : Assignment ell V) {b : ℕ} (Lp : GrVertex b V) (L₁ L₂ : GrVertex ell V) : Prop :=
  ∀ (h₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (h₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)),
    resLE h₁ (F L₁) = resLE h₂ (F L₂)

omit [Finite V] [Module.Finite F2 V] in
/-- **Both tops carrying the same local function makes them agree below.**  This is why the
privatized events of the first key inequality are agreement events. -/
theorem agreeAt_of_agreesWith {F : Assignment ell V} {U : Submodule F2 V} {f : LocalFun U}
    {b : ℕ} {Lp : GrVertex b V} {L₁ L₂ : GrVertex ell V}
    (h₁ : AgreesWith F U f L₁) (h₂ : AgreesWith F U f L₂) : AgreeAt F Lp L₁ L₂ := by
  intro hle₁ hle₂
  obtain ⟨hU₁, hF₁⟩ := h₁
  obtain ⟨hU₂, hF₂⟩ := h₂
  rw [hF₁, hF₂, resLE_trans, resLE_trans]

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- On the flag, the abstract indicator is dominated by the test's own integrand. -/
theorem indicator_agreeAt_le_agreeOn (F : Assignment ell V) {b : ℕ} (Lp : GrVertex b V)
    (L₁ L₂ : GrVertex ell V) (h₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (h₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) :
    (if AgreeAt F Lp L₁ L₂ then (1 : ℝ) else 0)
      ≤ agreeOn F (Lp : Submodule F2 V) L₁ L₂ := by
  classical
  by_cases hA : AgreeAt F Lp L₁ L₂
  · rw [ite_eq_left hA, agreeOn, dite_eq_left ⟨h₁, h₂⟩, ite_eq_left (hA h₁ h₂)]
  · rw [ite_eq_right hA]
    exact agreeOn_nonneg F _ L₁ L₂

/-! ## The instantiated statement -/

open Boolean
open Classical in
/-- **The local agreement bound, at the paper's predicate.**

For a sunflower of petals `W_i ≤ W` (codimension `s` each, pairwise meeting in codimension `2s`)
carrying local functions `g_i` that the table `F` matches on at least a `ρ` fraction of
`Gr(W,ℓ)`, the agreement test confined to `W` succeeds with probability at least

    m·(2^{sb}·ρ² - (m-1)·2^{-2s(2ℓ-b)}) .

The nested average in the conclusion is `agrTOn F b W` unfolded; it is written out because
`agrTOn` is defined in a module that imports this one. -/
theorem localAgreement_agreeOn {b s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (F : Assignment ell V) (g : ∀ i, LocalFun (Wi i))
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W)
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) :
    (I.card : ℝ) * (2 ^ (s * b) * ρ ^ 2
        - (I.card - 1) * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
      ≤ Probability.avgOn (zoom b (⊥ : Submodule F2 V) W) (fun Lp =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ =>
              agreeOn F (Lp : Submodule F2 V) L₁ L₂))) := by
  classical
  refine le_trans (localAgreement (s := s) hb hW I Wi
    (fun i L => AgreesWith F (Wi i) (g i) L) (fun Lp L₁ L₂ => AgreeAt F Lp L₁ L₂)
    hWiW hcodim hmeet (fun i L hL => hL.le) ?_ hρ0 hρ) ?_
  · -- on `S_i` the two tops carry the same `g_i`, so they agree below
    intro i _ t ht
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
    exact agreeAt_of_agreesWith h1 h2
  · -- and the abstract indicator is dominated by the test's integrand
    refine ThreeLin.avgOn_le_avgOn _ fun Lp hLp => ?_
    refine ThreeLin.avgOn_le_avgOn _ fun L₁ hL₁ => ?_
    refine ThreeLin.avgOn_le_avgOn _ fun L₂ hL₂ => ?_
    exact indicator_agreeAt_le_agreeOn F Lp L₁ L₂ (mem_zoom.1 hL₁).1 (mem_zoom.1 hL₂).1

/-! ## The good event, kept explicit

`localAgreement_agreeOn` keeps only the resulting bound on the agreement test.  The second key
inequality needs the event itself, so this section restates `keyOne_mass` at the `AgreesWith`
predicate and records the facts about the event used afterwards: its mass, that its members agree
below, and that its pieces are disjoint.
-/

open Boolean Grassmann
open Classical in
/-- The good event `⋁ᵢ (Sᵢ ∧ Pᵢ)` of the first key inequality at the paper's predicate: the
union over `i ∈ I` of the flag triples whose two tops both satisfy `F[L] = g_i|_L` and which lie
in the private part of `E_i` (both tops in `W_i`, but not both in any other `W_j`). -/
def goodEvent (b : ℕ) (W : Submodule F2 V) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (Wi : ι → Submodule F2 V) (F : Assignment ell V) (g : ∀ i, LocalFun (Wi i)) :
    Finset (GrVertex b V × GrVertex ell V × GrVertex ell V) :=
  I.biUnion fun i => flagAgree b ell W (AgreesWith F (Wi i) (g i))
    ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i

open Boolean
open Classical in
/-- **The first key inequality, with the event kept.**  Same bound as `localAgreement_agreeOn`,
but stated on the mass of `goodEvent` rather than on the agreement test. -/
theorem le_prob_goodEvent {b s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (F : Assignment ell V) (g : ∀ i, LocalFun (Wi i))
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W)
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) :
    (I.card : ℝ) * (2 ^ (s * b) * ρ ^ 2
        - (I.card - 1) * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
      ≤ prob (flagWeight b ell W) (goodEvent b W I Wi F g) :=
  keyOne_mass hb hW I Wi (fun i L => AgreesWith F (Wi i) (g i) L) hWiW hcodim hmeet
    (fun _i _L hL => hL.le) hρ0 hρ

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- Members of the good event lie on the flag and have agreeing labels; this is the hypothesis of
the second key inequality. -/
theorem goodEvent_agreeAt {b : ℕ} {W : Submodule F2 V} {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {Wi : ι → Submodule F2 V} {F : Assignment ell V} {g : ∀ i, LocalFun (Wi i)}
    {t : GrVertex b V × GrVertex ell V × GrVertex ell V} (ht : t ∈ goodEvent b W I Wi F g) :
    t ∈ flagTriples b ell W ∧ AgreeAt F t.1 t.2.1 t.2.2 := by
  classical
  obtain ⟨i, -, hti⟩ := Finset.mem_biUnion.1 ht
  obtain ⟨htf, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hti).1
  exact ⟨htf, agreeAt_of_agreesWith h1 h2⟩

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- The good event's pieces are pairwise disjoint, so its mass is their sum. -/
theorem goodEvent_pairwiseDisjoint {b : ℕ} (W : Submodule F2 V) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (Wi : ι → Submodule F2 V) (F : Assignment ell V)
    (g : ∀ i, LocalFun (Wi i)) :
    (I : Set ι).PairwiseDisjoint fun i =>
      flagAgree b ell W (AgreesWith F (Wi i) (g i))
        ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i := by
  classical
  intro i hi j hj hij
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right
      (privatePart_disjoint I _ hi hj hij))

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- On the `i`-th piece the table matches the `i`-th petal's function at the first top. -/
theorem agreesWith_of_mem_goodEvent_piece {b : ℕ} {W : Submodule F2 V} {ι : Type*}
    [DecidableEq ι] {I : Finset ι} {Wi : ι → Submodule F2 V} {F : Assignment ell V}
    {g : ∀ i, LocalFun (Wi i)} {i : ι}
    {t : GrVertex b V × GrVertex ell V × GrVertex ell V}
    (ht : t ∈ flagAgree b ell W (AgreesWith F (Wi i) (g i))
      ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i) :
    t ∈ flagTriples b ell W ∧ AgreesWith F (Wi i) (g i) t.2.1 := by
  classical
  obtain ⟨htf, h1, -⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 ht).1
  exact ⟨htf, h1⟩

/-! ## Comparison with `Occurrence`

`UniqueGames.DKKMS.AgreementTest.Occurrence` measures agreement with a `Pair` through the
`dite`-valued `agreesWith`; the first key inequality is stated with the `Prop`-valued
`AgreesWith`.  The two indicators are equal, so the paper's occurrence hypothesis is an input to
the first key inequality. -/

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- The two spellings of "the table matches the pair on `L`" agree. -/
theorem indicator_agreesWith_eq (F : Assignment ell V) (p : Pair V) (L : GrVertex ell V) :
    (if AgreesWith F p.W p.g L then (1 : ℝ) else 0) = agreesWith F p L := by
  classical
  unfold agreesWith
  by_cases h : (L : Submodule F2 V) ≤ p.W
  · rw [dite_eq_left h]
    by_cases hF : F L = resLE h p.g
    · rw [ite_eq_left ⟨h, hF⟩, ite_eq_left hF]
    · rw [ite_eq_right fun hA => hF (hA.2), ite_eq_right hF]
  · rw [dite_eq_right h, ite_eq_right fun hA => h hA.le]

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- `agrWith` at `Q = ⊥` is the density of `AgreesWith` over `Gr(W,ℓ)`. -/
theorem agrWith_bot_eq_avgOn (F : Assignment ell V) (p : Pair V) :
    agrWith F (⊥ : Submodule F2 V) p
      = Probability.avgOn (zoom ell (⊥ : Submodule F2 V) p.W)
          (fun L => if AgreesWith F p.W p.g L then (1 : ℝ) else 0) :=
  avgOn_congr _ fun L _ => (indicator_agreesWith_eq F p L).symm

open Boolean Grassmann
open Classical in
/-- **The paper's occurrence hypothesis, transferred to the ambient window.**  If `(g, W')`
occurs in `F` with threshold `τ` and `W'` has codimension `s` in `W`, then `F` matches it on at
least a `τ·2^{-s(ℓ+1)}` fraction of `Gr(W,ℓ)`, which is the input of the first key inequality. -/
theorem le_avgOn_of_occurs {F : Assignment ell V} {τ : ℕ → ℝ} {p : Pair V} {W : Submodule F2 V}
    {s : ℕ} (hp : Occurs F τ p) (hpW : p.W ≤ W)
    (hcodim : Module.finrank F2 p.W + s = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 p.W)
    (hτ0 : 0 ≤ τ (submoduleCodim p.W)) :
    τ (submoduleCodim p.W) / 2 ^ (s * (ell + 1))
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if AgreesWith F p.W p.g L then (1 : ℝ) else 0) := by
  classical
  refine le_avgOn_zoom_of_avgOn_below hpW hcodim hdim _ (fun L hL => hL.le) hτ0 ?_
  rw [← agrWith_bot_eq_avgOn]
  exact hp

open Boolean Grassmann
open Classical in
/-- **The sharp occurrence transfer.**  `le_avgOn_of_occurs` with
`le_avgOn_zoom_of_avgOn_below_sharp` in place of the cruder transfer: the density over `Gr(W,ℓ)`
is `τ/(2·2^{sℓ})` rather than `τ/2^{s(ℓ+1)}`, which makes the output of the first key inequality
independent of `s`. -/
theorem le_avgOn_of_occurs_sharp {F : Assignment ell V} {τ : ℕ → ℝ} {p : Pair V}
    {W : Submodule F2 V} {s : ℕ} (hp : Occurs F τ p) (hpW : p.W ≤ W)
    (hcodim : Module.finrank F2 p.W + s = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 p.W)
    (hsmall : 2 * (s : ℝ)
      * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1)
    (hτ0 : 0 ≤ τ (submoduleCodim p.W)) :
    τ (submoduleCodim p.W) / (2 * 2 ^ (s * ell))
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if AgreesWith F p.W p.g L then (1 : ℝ) else 0) := by
  classical
  refine le_avgOn_zoom_of_avgOn_below_sharp hpW hcodim hdim hsmall _ (fun L hL => hL.le) hτ0 ?_
  rw [← agrWith_bot_eq_avgOn]
  exact hp

end UniqueGames.DKKMS
