import Grassmann.Counting.Containment

/-!
# The test-side lemma, step (a): most window members meet `H` trivially

`maximal_respects_sideCondition`, the test-side lemma of Section 3.5 of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?", argues
on `H' = W ⊓ H`: almost every `L` in the window `Zoom[Q,W]` meets `H` trivially, and on the classes
of those members invariance supplies a function computing `F`.  This file proves the "almost
every".

The count is exact, not asymptotic.  A window member meeting `H` nontrivially contains a nonzero
vector of `H ⊓ W`, which lies outside `Q` because `Q ⊓ H = ⊥`.  So these members are covered by
the `2^{dim (H ⊓ W)} - 1` smaller windows `Zoom[Q ⊔ ⟨v⟩, W]`, each a
`(2^{ℓ-q} - 1)/(2^{w-q} - 1)` share of the whole by the incidence recursion
`grCard_mul_pow_sub_one`.

Multiplying out, the proportion of such members is at most `2^{h + ℓ + 1 - w}`
(`card_zoom_bad_mul_pow_le`), where `h = dim H` and `w = dim W`.  In the application `w ≥ n - r`
and `h + 2ℓ ≤ n`, so the exponent is at most `r + 1 - ℓ`.  This step uses the genericity
hypothesis `Q ⊓ H = ⊥` and the dimension hypothesis `dim H + 2ℓ ≤ n`, both added to the paper's
statement; `UniqueGames.DKKMS.TestSide.Counterexample` shows the lemma fails without the first.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell q : ℕ}

/-! ## The window through a fixed vector -/

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The members of `Zoom[Q, W]` containing `v` are the members of `Zoom[Q ⊔ ⟨v⟩, W]`. -/
theorem zoom_filter_mem_eq (ell : ℕ) (Q W : Submodule F2 V) {v : V} :
    ((zoom ell Q W).filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V))
      = zoom ell (Q ⊔ Submodule.span F2 {v}) W := by
  classical
  ext L
  simp only [Finset.mem_filter, mem_zoom, sup_le_iff, Submodule.span_singleton_le_iff_mem]
  tauto

omit [Module.Finite F2 V] in
/-- Adjoining a vector outside `Q` raises the dimension by exactly one. -/
theorem finrank_sup_span_singleton {Q : Submodule F2 V} {v : V} (hv : v ∉ Q) :
    Module.finrank F2 (Q ⊔ Submodule.span F2 {v} : Submodule F2 V)
      = Module.finrank F2 Q + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Q.zero_mem)
  have hdisj : Disjoint Q (Submodule.span F2 {v}) :=
    Submodule.disjoint_span_singleton.2 fun h => absurd h hv
  have hinf : (Q ⊓ Submodule.span F2 {v} : Submodule F2 V) = ⊥ := disjoint_iff.1 hdisj
  have hkey := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span F2 {v})
  rw [hinf, finrank_bot, finrank_span_singleton hv0] at hkey
  omega

open Boolean Grassmann
open Classical in
/-- For `v ∈ W \ Q`, `Q ≤ W` and `dim Q = q < ℓ`, the members of `Zoom[Q, W]` containing `v` number
`grCard (dim W - (q + 1)) (ℓ - (q + 1))`. -/
theorem card_zoom_filter_mem {Q W : Submodule F2 V} {v : V} (hvW : v ∈ W) (hvQ : v ∉ Q)
    (hQW : Q ≤ W) (hQ : Module.finrank F2 Q = q) (hq : q < ell) :
    ((zoom ell Q W).filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V)).card
      = grCard (Module.finrank F2 W - (q + 1)) (ell - (q + 1)) := by
  classical
  rw [zoom_filter_mem_eq]
  refine card_zoom_eq_grCard ?_ (finrank_sup_span_singleton hvQ ▸ hQ ▸ rfl) (by omega)
  exact sup_le hQW (by rwa [Submodule.span_singleton_le_iff_mem])

/-! ## The members meeting `H` -/

open Boolean
open Classical in
/-- The nonzero vectors of a subspace, as a `Finset` of `V`. -/
def nzFinset (P : Submodule F2 V) : Finset V :=
  (Finset.univ.filter fun v : V => v ∈ P).erase 0

open Boolean
omit [Module.Finite F2 V] in
open Classical in
@[simp] theorem mem_nzFinset {P : Submodule F2 V} {v : V} :
    v ∈ nzFinset P ↔ v ∈ P ∧ v ≠ 0 := by
  simp [nzFinset, and_comm]

open Boolean
omit [Module.Finite F2 V] in
open Classical in
theorem card_nzFinset (P : Submodule F2 V) :
    (nzFinset P).card = 2 ^ Module.finrank F2 P - 1 :=
  card_filter_mem_erase_zero P

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- Every member of `Zoom[Q, W]` meeting `H` nontrivially contains a nonzero vector `v` of `H ⊓ W`,
so lies in the window members containing `v`. -/
theorem zoom_bad_subset_biUnion {Q W H : Submodule F2 V} :
    ((zoom ell Q W).filter fun L : GrVertex ell V => ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥)
      ⊆ (nzFinset (H ⊓ W)).biUnion fun v =>
          (zoom ell Q W).filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V) := by
  classical
  intro L hL
  obtain ⟨hLmem, hne⟩ := Finset.mem_filter.1 hL
  obtain ⟨x, hx, hx0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  obtain ⟨hxL, hxH⟩ := Submodule.mem_inf.1 hx
  have hxW : x ∈ W := (mem_zoom.1 hLmem).2 hxL
  exact Finset.mem_biUnion.2 ⟨x, mem_nzFinset.2 ⟨Submodule.mem_inf.2 ⟨hxH, hxW⟩, hx0⟩,
    Finset.mem_filter.2 ⟨hLmem, hxL⟩⟩

open Boolean Grassmann
open Classical in
/-- If `Q ⊓ H = ⊥`, `Q ≤ W` and `dim Q = q < ℓ`, the members of `Zoom[Q, W]` meeting `H`
nontrivially number at most `(2^{dim (H ⊓ W)} - 1) · grCard (dim W - (q + 1)) (ℓ - (q + 1))`. -/
theorem card_zoom_bad_le {Q W H : Submodule F2 V} (hQH : Q ⊓ H = ⊥) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q < ell) :
    ((zoom ell Q W).filter fun L : GrVertex ell V => ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card
      ≤ (2 ^ Module.finrank F2 (H ⊓ W : Submodule F2 V) - 1)
          * grCard (Module.finrank F2 W - (q + 1)) (ell - (q + 1)) := by
  classical
  refine le_trans (Finset.card_le_card zoom_bad_subset_biUnion) ?_
  refine le_trans (Finset.card_biUnion_le) ?_
  have hterm : ∀ v ∈ nzFinset (H ⊓ W),
      ((zoom ell Q W).filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V)).card
        = grCard (Module.finrank F2 W - (q + 1)) (ell - (q + 1)) := by
    intro v hv
    obtain ⟨hvHW, hv0⟩ := mem_nzFinset.1 hv
    obtain ⟨hvH, hvW⟩ := Submodule.mem_inf.1 hvHW
    have hvQ : v ∉ Q := by
      intro hvQ
      have : v ∈ (Q ⊓ H : Submodule F2 V) := Submodule.mem_inf.2 ⟨hvQ, hvH⟩
      rw [hQH] at this
      exact hv0 (Submodule.mem_bot F2 |>.1 this)
    exact card_zoom_filter_mem hvW hvQ hQW hQ hq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_nzFinset]

/-! ## The proportion of members meeting `H`

The incidence recursion turns the count into a share of the whole window, with no division:
`grCard (w-q) (ℓ-q) · (2^{ℓ-q} - 1) = (2^{w-q} - 1) · grCard (w-q-1) (ℓ-q-1)`.
-/

open Boolean Grassmann
open Classical in
/-- With `B` the members of `Z = Zoom[Q, W]` meeting `H` nontrivially and `Q ⊓ H = ⊥`, `Q ≤ W`,
`dim Q = q < ℓ`: `|B| · (2^{dim W - q} - 1) ≤ (2^{dim (H ⊓ W)} - 1) · (2^{ℓ-q} - 1) · |Z|`. -/
theorem card_zoom_bad_mul_le {Q W H : Submodule F2 V} (hQH : Q ⊓ H = ⊥) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q < ell) (_hell : ell ≤ Module.finrank F2 W) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card
        * (2 ^ (Module.finrank F2 W - q) - 1)
      ≤ (2 ^ Module.finrank F2 (H ⊓ W : Submodule F2 V) - 1)
          * ((2 ^ (ell - q) - 1) * (zoom ell Q W).card) := by
  classical
  have hZ : (zoom ell Q W).card = grCard (Module.finrank F2 W - q) (ell - q) :=
    card_zoom_eq_grCard hQW hQ (le_of_lt hq)
  have hrec := grCard_mul_pow_sub_one (Module.finrank F2 W - q) (ell - q) (by omega)
  have hstep : ((zoom ell Q W).filter fun L : GrVertex ell V =>
      ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card
        * (2 ^ (Module.finrank F2 W - q) - 1)
      ≤ (2 ^ Module.finrank F2 (H ⊓ W : Submodule F2 V) - 1)
          * grCard (Module.finrank F2 W - (q + 1)) (ell - (q + 1))
          * (2 ^ (Module.finrank F2 W - q) - 1) :=
    Nat.mul_le_mul_right _ (card_zoom_bad_le hQH hQW hQ hq)
  refine le_trans hstep (le_of_eq ?_)
  have hsub : Module.finrank F2 W - (q + 1) = Module.finrank F2 W - q - 1 := by omega
  have hsub' : ell - (q + 1) = ell - q - 1 := by omega
  rw [hsub, hsub', hZ, mul_assoc]
  congr 1
  calc grCard (Module.finrank F2 W - q - 1) (ell - q - 1) * (2 ^ (Module.finrank F2 W - q) - 1)
      = (2 ^ (Module.finrank F2 W - q) - 1)
          * grCard (Module.finrank F2 W - q - 1) (ell - q - 1) := by ring
    _ = grCard (Module.finrank F2 W - q) (ell - q) * (2 ^ (ell - q) - 1) := hrec.symm
    _ = (2 ^ (ell - q) - 1) * grCard (Module.finrank F2 W - q) (ell - q) := by ring

open Boolean Grassmann
open Classical in
/-- `Pr_{L ∈ Zoom[Q,W]}[L ⊓ H ≠ ⊥] ≤ 2^{h + ℓ + 1 - w}`, cleared of division: with `B` the members
meeting `H` nontrivially, `|B| · 2^w ≤ 2^{h + ℓ + 1} · |Zoom[Q, W]|`, where `h = dim H` and
`w = dim W`.

In the application `w ≥ n - r` and `h + 2ℓ ≤ n`, so the exponent is at most `r + 1 - ℓ` and the
proportion is negligible for large `ℓ`. -/
theorem card_zoom_bad_mul_pow_le {Q W H : Submodule F2 V} (hQH : Q ⊓ H = ⊥) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q < ell) (hell : ell ≤ Module.finrank F2 W) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card
        * 2 ^ Module.finrank F2 W
      ≤ 2 ^ (Module.finrank F2 H + ell + 1) * (zoom ell Q W).card := by
  classical
  set bad := ((zoom ell Q W).filter fun L : GrVertex ell V =>
    ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card with hbad
  set w := Module.finrank F2 W with hw
  set h := Module.finrank F2 H with hh
  set Z := (zoom ell Q W).card with hZdef
  -- the two estimates `2^{w-q} - 1 ≥ 2^{w-q-1}` and `dim (H ⊓ W) ≤ dim H`
  have hpow : 2 ^ (w - q - 1) ≤ 2 ^ (w - q) - 1 := by
    have h1 : (2 : ℕ) ^ (w - q) = 2 * 2 ^ (w - q - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : (1 : ℕ) ≤ 2 ^ (w - q - 1) := Nat.one_le_two_pow
    omega
  have hinf : Module.finrank F2 (H ⊓ W : Submodule F2 V) ≤ h :=
    Submodule.finrank_mono inf_le_left
  have hleft : bad * 2 ^ (w - q - 1) ≤ bad * (2 ^ (w - q) - 1) := Nat.mul_le_mul_left _ hpow
  have hmain := card_zoom_bad_mul_le (H := H) hQH hQW hQ hq hell
  have hright : (2 ^ Module.finrank F2 (H ⊓ W : Submodule F2 V) - 1) * ((2 ^ (ell - q) - 1) * Z)
      ≤ 2 ^ h * (2 ^ (ell - q) * Z) := by
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) hinf)
  have hcore : bad * 2 ^ (w - q - 1) ≤ 2 ^ h * (2 ^ (ell - q) * Z) :=
    le_trans hleft (le_trans hmain hright)
  -- multiply through by `2^{q+1}`
  have hmul := Nat.mul_le_mul_right (2 ^ (q + 1)) hcore
  have hL : bad * 2 ^ (w - q - 1) * 2 ^ (q + 1) = bad * 2 ^ w := by
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hR : 2 ^ h * (2 ^ (ell - q) * Z) * 2 ^ (q + 1) = 2 ^ (h + ell + 1) * Z := by
    have hexp : h + (ell - q) + (q + 1) = h + ell + 1 := by omega
    calc 2 ^ h * (2 ^ (ell - q) * Z) * 2 ^ (q + 1)
        = 2 ^ h * 2 ^ (ell - q) * 2 ^ (q + 1) * Z := by ring
      _ = 2 ^ (h + (ell - q) + (q + 1)) * Z := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (h + ell + 1) * Z := by rw [hexp]
  rwa [hL, hR] at hmul

open Boolean Grassmann
open Classical in
/-- The bound of `card_zoom_bad_mul_pow_le` with `dim (H ⊓ W)` in place of `dim H`:
`|B| · 2^{dim W} ≤ 2^{dim (H ⊓ W) + ℓ + 1} · |Zoom[Q, W]|`.  This is sharper when `H ⊓ W` is much
smaller than `H`. -/
theorem card_zoom_bad_mul_pow_inf_le {Q W H : Submodule F2 V} (hQH : Q ⊓ H = ⊥)
    (hQW : Q ≤ W) (hQ : Module.finrank F2 Q = q) (hq : q < ell)
    (hell : ell ≤ Module.finrank F2 W) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card
        * 2 ^ Module.finrank F2 W
      ≤ 2 ^ (Module.finrank F2 (H ⊓ W : Submodule F2 V) + ell + 1)
          * (zoom ell Q W).card := by
  classical
  set bad := ((zoom ell Q W).filter fun L : GrVertex ell V =>
    ((L : Submodule F2 V) ⊓ H : Submodule F2 V) ≠ ⊥).card with hbad
  set w := Module.finrank F2 W with hw
  set h := Module.finrank F2 (H ⊓ W : Submodule F2 V) with hh
  set Z := (zoom ell Q W).card with hZdef
  have hpow : 2 ^ (w - q - 1) ≤ 2 ^ (w - q) - 1 := by
    have h1 : (2 : ℕ) ^ (w - q) = 2 * 2 ^ (w - q - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : (1 : ℕ) ≤ 2 ^ (w - q - 1) := Nat.one_le_two_pow
    omega
  have hleft : bad * 2 ^ (w - q - 1) ≤ bad * (2 ^ (w - q) - 1) :=
    Nat.mul_le_mul_left _ hpow
  have hmain := card_zoom_bad_mul_le (H := H) hQH hQW hQ hq hell
  have hright : (2 ^ Module.finrank F2 (H ⊓ W : Submodule F2 V) - 1)
        * ((2 ^ (ell - q) - 1) * Z)
      ≤ 2 ^ h * (2 ^ (ell - q) * Z) := by
    rw [hh]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hcore : bad * 2 ^ (w - q - 1) ≤ 2 ^ h * (2 ^ (ell - q) * Z) :=
    le_trans hleft (le_trans hmain hright)
  have hmul := Nat.mul_le_mul_right (2 ^ (q + 1)) hcore
  have hL : bad * 2 ^ (w - q - 1) * 2 ^ (q + 1) = bad * 2 ^ w := by
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hR : 2 ^ h * (2 ^ (ell - q) * Z) * 2 ^ (q + 1)
      = 2 ^ (h + ell + 1) * Z := by
    have hexp : h + (ell - q) + (q + 1) = h + ell + 1 := by omega
    calc 2 ^ h * (2 ^ (ell - q) * Z) * 2 ^ (q + 1)
        = 2 ^ h * 2 ^ (ell - q) * 2 ^ (q + 1) * Z := by ring
      _ = 2 ^ (h + (ell - q) + (q + 1)) * Z := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (h + ell + 1) * Z := by rw [hexp]
  rwa [hL, hR] at hmul

end UniqueGames.DKKMS
