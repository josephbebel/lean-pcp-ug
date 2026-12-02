import UniqueGames.DKKMS.ListDecoding.FlagTriples
import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.Reduction.EdgeDist

/-!
# The first key inequality of the DKKMS list-decoding lemma

In the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, the
first key inequality is

    Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]  =  ∑ᵢ Pr[Sᵢ ∧ Pᵢ]  ≥  τ⁴/4 .

With the flag triple space of `UniqueGames.DKKMS.ListDecoding.FlagTriples`, its events are
Finsets in one probability space and their masses can be estimated.  Two estimates are needed,
and they pull in opposite directions:

* an **upper** bound on `Pr[E_i ∩ E_j] = Pr[L₁, L₂ ⊆ W_i ⊓ W_j]`, which controls the cost of
  privatization (`UniqueGames.DKKMS.ListDecoding.PrivateEvents`);
* a **lower** bound on `Pr[S_i]`, the event that `F` additionally agrees with `g_i` on both
  tops.

Both are obtained by conditioning on the flag's bottom.  The upper bound
(`avgOn_flagTriples_below_le`) is the product of `2^{-cb}` for the bottom and `2^{-c(ℓ-b)}` for
each top, i.e. `2^{-c(2ℓ-b)}`: the paper's figure, exactly rather than approximately.

The lower bound (`le_avgOn_flagTriples_agree`) is the formal counterpart of the paper's
`E_R[p(R)²] ≥ E_R[p(R)]²`.  Plain Jensen is not enough: it gives `(E[q_i])²`, short of the target
by `2^{sb}`.  The proof uses instead `sq_avgOn_le_mul_avgOn_indicator`, Cauchy–Schwarz against
the support: `q_i` vanishes unless the bottom already lies in `W_i`, so
`(E[q_i])² ≤ E[q_i²]·Pr[L'' ⊆ W_i]`, and dividing by the upper bound on `Pr[L'' ⊆ W_i]` restores
the missing `2^{sb}`.

The two estimates give the first key inequality (`keyOne_mass`) and the local agreement bound
(`localAgreement`).  The rest of the file chooses the number of petals `m`
(`exists_petal_count`, its sharp forms, and `exists_uniform_petal_count_vec` for all
codimensions at once), shows the resulting bound is `τ⁴/(8·2^{4s})` independently of `ℓ`
(`keyOne_bound_eq`), and bounds `m` explicitly (`petal_count_bound`, `petal_count_eq`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open scoped BigOperators
open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## Two elementary facts about `Probability.avgOn` -/

omit [Finite V] [Module.Finite F2 V] in
/-- An average of zeros is zero, on the empty set too. -/
theorem avgOn_eq_zero_of_forall {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, f x = 0) : Probability.avgOn s f = 0 := by
  classical
  rw [avgOn_congr _ h]
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
  · rw [dite_eq_right hc]
    simp

omit [Finite V] [Module.Finite F2 V] in
/-- An average of nonnegatives is nonnegative. -/
theorem avgOn_nonneg {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ Probability.avgOn s f := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
  · rw [dite_eq_right hc]
    exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

/-! ## The bottom is forced into `U` -/

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- If the bottom of the flag is not inside `U`, no top is either. -/
theorem avgOn_zoom_below_eq_zero {b ell : ℕ} {W U : Submodule F2 V} {Lp : GrVertex b V}
    (hLp : ¬ (Lp : Submodule F2 V) ≤ U) :
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) W)
      (fun L : GrVertex ell V => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0) = 0 := by
  classical
  have hzero : ∀ L ∈ zoom ell (Lp : Submodule F2 V) W,
      (if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0) = 0 := by
    intro L hL
    exact ite_eq_right fun hLU => hLp (le_trans (mem_zoom.1 hL).1 hLU)
  exact avgOn_eq_zero_of_forall hzero

/-! ## The upper bound -/

open Boolean Grassmann
open Classical in
/-- **`Pr[L₁, L₂ ⊆ U] ≤ 2^{-cb} · (2^{-c(ℓ-b)})²`** for `U` of codimension `c` in `W`.

Expanding, this is `2^{-c(2ℓ-b)}`: the paper's `Pr[E_i] = 2^{-s(2ℓ-b)}` at `c = s`, and its
`Pr[E_i ∩ E_j] = 2^{-2s(2ℓ-b)}` at `c = 2s`.  Both hold here as inequalities with no error
term. -/
theorem avgOn_flagTriples_below_le {b ell c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W) :
    Probability.avgOn (flagTriples b ell W)
        (fun t => (if (t.2.1 : Submodule F2 V) ≤ U then (1 : ℝ) else 0)
                * (if (t.2.2 : Submodule F2 V) ≤ U then (1 : ℝ) else 0))
      ≤ 1 / 2 ^ (c * b) * (1 / 2 ^ (c * (ell - b))) ^ 2 := by
  classical
  rw [avgOn_flagTriples_prod hb hW
    (fun _ L => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0)]
  -- pointwise: the inner average vanishes unless the bottom is already inside `U`
  have hpt : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (Probability.avgOn (zoom ell (Lp : Submodule F2 V) W)
        (fun L : GrVertex ell V => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0)) ^ 2
        ≤ (1 / 2 ^ (c * (ell - b))) ^ 2
          * (if (Lp : Submodule F2 V) ≤ U then (1 : ℝ) else 0) := by
    intro Lp hLp
    by_cases hLpU : (Lp : Submodule F2 V) ≤ U
    · rw [ite_eq_left hLpU, mul_one]
      have hle := avgOn_zoom_below_le (ell := ell) (q := b) (c := c) hLpU hUW Lp.2 hb hU
      have hnn : (0 : ℝ) ≤ Probability.avgOn (zoom ell (Lp : Submodule F2 V) W)
          (fun L : GrVertex ell V => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0) :=
        avgOn_nonneg fun L _ => by positivity
      exact pow_le_pow_left₀ hnn hle 2
    · rw [avgOn_zoom_below_eq_zero (ell := ell) (W := W) hLpU, ite_eq_right hLpU, mul_zero]
      norm_num
  refine le_trans (ThreeLin.avgOn_le_avgOn _ hpt) ?_
  rw [avgOn_const_mul, mul_comm (1 / 2 ^ (c * b)) ((1 / 2 ^ (c * (ell - b))) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using
    avgOn_zoom_below_le (ell := b) (q := 0) (c := c) bot_le hUW (by simp) (Nat.zero_le _) hU

/-! ## The lower bound -/

open Boolean Grassmann
open Classical in
/-- **`Pr[S_i] ≥ 2^{cb} · (Pr_{L ∈ Gr(W,ℓ)}[P L])²`**, where `P` is any property forcing
`L ⊆ U` (in the application, "`F[L] = g_i|_L`").

Without the factor `2^{cb}` (Jensen alone) the bound would fall short of the paper's
`2^{-s(2ℓ-b)}τ²` by exactly that factor, and the first key inequality would be exponentially
small in `ℓ` instead of constant.  The factor comes from Cauchy–Schwarz against the support
(`sq_avgOn_le_mul_avgOn_indicator`): the inner average vanishes unless the bottom `L''` already
lies in `U`, and the mass of that support is at most `2^{-cb}`. -/
theorem le_avgOn_flagTriples_agree {b ell c : ℕ} {W U : Submodule F2 V}
    (hb : b ≤ ell) (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (P : GrVertex ell V → Prop) [DecidablePred P]
    (hP : ∀ L : GrVertex ell V, P L → (L : Submodule F2 V) ≤ U) :
    2 ^ (c * b) * (Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if P L then (1 : ℝ) else 0)) ^ 2
      ≤ Probability.avgOn (flagTriples b ell W)
          (fun t => (if P t.2.1 then (1 : ℝ) else 0) * (if P t.2.2 then (1 : ℝ) else 0)) := by
  classical
  set s := zoom b (⊥ : Submodule F2 V) W with hs
  set q : GrVertex b V → ℝ := fun Lp =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L => if P L then (1 : ℝ) else 0) with hqdef
  rw [avgOn_flagTriples_prod hb hW (fun _ L => if P L then (1 : ℝ) else 0)]
  -- the mean of `q` is the plain agreement of `P` inside `W`
  have hflag : Probability.avgOn s q
      = Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W) (fun L => if P L then (1 : ℝ) else 0) :=
    avgOn_zoom_flag hb hW _
  -- `q` is supported on the bottoms already inside `U`
  have hoff : ∀ Lp ∈ s, Lp ∉ zoom b (⊥ : Submodule F2 V) U → q Lp = 0 := by
    intro Lp _ hnot
    have hLpU : ¬ (Lp : Submodule F2 V) ≤ U := fun h => hnot (mem_zoom.2 ⟨bot_le, h⟩)
    refine avgOn_eq_zero_of_forall fun L hL => ?_
    exact ite_eq_right fun hPL => hLpU (le_trans (mem_zoom.1 hL).1 (hP L hPL))
  have hCS := sq_avgOn_le_mul_avgOn_indicator s (zoom b (⊥ : Submodule F2 V) U) q hoff
  -- the support has mass at most `2^{-cb}`
  have hD : Probability.avgOn s (fun Lp => if Lp ∈ zoom b (⊥ : Submodule F2 V) U then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ (c * b) := by
    have hcongr : ∀ Lp ∈ s, (if Lp ∈ zoom b (⊥ : Submodule F2 V) U then (1 : ℝ) else 0)
        = (if (Lp : Submodule F2 V) ≤ U then (1 : ℝ) else 0) := by
      intro Lp _
      by_cases h : (Lp : Submodule F2 V) ≤ U
      · rw [ite_eq_left (mem_zoom.2 ⟨bot_le, h⟩), ite_eq_left h]
      · rw [ite_eq_right fun hm => h (mem_zoom.1 hm).2, ite_eq_right h]
    rw [avgOn_congr _ hcongr]
    have hz := avgOn_zoom_below_le (ell := b) (q := 0) (c := c) bot_le hUW (by simp)
      (Nat.zero_le _) hU
    rw [Nat.sub_zero] at hz
    rw [hs]
    exact hz
  have hnn : 0 ≤ Probability.avgOn s (fun Lp => q Lp ^ 2) :=
    avgOn_nonneg fun Lp _ => sq_nonneg _
  have h1 : (Probability.avgOn s q) ^ 2 ≤ Probability.avgOn s (fun Lp => q Lp ^ 2) * (1 / 2 ^ (c * b)) :=
    le_trans hCS (mul_le_mul_of_nonneg_left hD hnn)
  have hpow : (0 : ℝ) < 2 ^ (c * b) := by positivity
  rw [← hflag]
  calc 2 ^ (c * b) * (Probability.avgOn s q) ^ 2
      ≤ 2 ^ (c * b) * (Probability.avgOn s (fun Lp => q Lp ^ 2) * (1 / 2 ^ (c * b))) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hpow)
    _ = Probability.avgOn s (fun Lp => q Lp ^ 2) := by field_simp

/-! ## The events, and the first key inequality

The two estimates above are attached to Finset events in the flag triple space and fed to
`prob_biUnion_private_ge_const`.  The result is the paper's

    Pr[⋁_i (S_i ∧ P_i)]  =  ∑_i Pr[S_i ∧ P_i]  ≥  m·(τ²·2^{-s(2ℓ-b)} - (m-1)·2^{-2s(2ℓ-b)}) ,

with the sunflower's genericity entering only through `hmeet`.
-/

section Assembly

variable {b ell : ℕ}

open Boolean Grassmann
open Classical in
/-- The triples both of whose tops lie in `U`.  This is the paper's `E_i` at `U = W_i`, and
`E_i ∩ E_j` at `U = W_i ⊓ W_j`. -/
def flagBelow (b ell : ℕ) (W U : Submodule F2 V) :
    Finset (GrVertex b V × GrVertex ell V × GrVertex ell V) :=
  (flagTriples b ell W).filter fun t =>
    (t.2.1 : Submodule F2 V) ≤ U ∧ (t.2.2 : Submodule F2 V) ≤ U

open Boolean Grassmann
open Classical in
/-- The triples on both of whose tops `P` holds.  This is the paper's `S_i`. -/
def flagAgree (b ell : ℕ) (W : Submodule F2 V) (P : GrVertex ell V → Prop) :
    Finset (GrVertex b V × GrVertex ell V × GrVertex ell V) :=
  (flagTriples b ell W).filter fun t => P t.2.1 ∧ P t.2.2

/-- The uniform weight on the flag triple space. -/
def flagWeight (b ell : ℕ) (W : Submodule F2 V) :
    GrVertex b V × GrVertex ell V × GrVertex ell V → ℝ :=
  fun t => if t ∈ flagTriples b ell W then (1 : ℝ) / (flagTriples b ell W).card else 0

omit [Module.Finite F2 V] in
theorem flagWeight_nonneg (b ell : ℕ) (W : Submodule F2 V) (t : _) :
    0 ≤ flagWeight b ell W t := uniform_weight_nonneg _ _

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The mass of an event under the uniform weight is the average of its indicator. -/
theorem prob_flagWeight (b ell : ℕ) (W : Submodule F2 V)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V)) :
    prob (flagWeight b ell W) A
      = Probability.avgOn (flagTriples b ell W) (fun t => if t ∈ A then (1 : ℝ) else 0) :=
  prob_uniform_eq_avgOn _ _

omit [Finite V] [Module.Finite F2 V] in
/-- Two indicators multiply to the indicator of the conjunction. -/
theorem ite_and_mul {p q : Prop} [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℝ) else 0) = (if p then (1 : ℝ) else 0) * (if q then (1 : ℝ) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- `E_i ∩ E_j` is again a `flagBelow`, at the intersection. -/
theorem flagBelow_inter (b ell : ℕ) (W U U' : Submodule F2 V) :
    flagBelow b ell W U ∩ flagBelow b ell W U' = flagBelow b ell W (U ⊓ U') := by
  classical
  ext t
  simp only [flagBelow, Finset.mem_inter, Finset.mem_filter, le_inf_iff]
  tauto

open Boolean
open Classical in
/-- The mass of `flagBelow`, as the average computed by `avgOn_flagTriples_below_le`. -/
theorem prob_flagBelow_le {c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W) :
    prob (flagWeight b ell W) (flagBelow b ell W U)
      ≤ 1 / 2 ^ (c * b) * (1 / 2 ^ (c * (ell - b))) ^ 2 := by
  classical
  rw [prob_flagWeight]
  refine le_trans (le_of_eq (avgOn_congr _ fun t ht => ?_))
    (avgOn_flagTriples_below_le (U := U) hb hW hUW hU)
  simp only [flagBelow, Finset.mem_filter]
  by_cases h1 : (t.2.1 : Submodule F2 V) ≤ U <;> by_cases h2 : (t.2.2 : Submodule F2 V) ≤ U <;>
    simp [ht, h1, h2]

open Boolean Grassmann
open Classical in
/-- The mass of `flagAgree`, as the average bounded by `le_avgOn_flagTriples_agree`. -/
theorem le_prob_flagAgree {c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (P : GrVertex ell V → Prop) (hP : ∀ L : GrVertex ell V, P L → (L : Submodule F2 V) ≤ U) :
    2 ^ (c * b) * (Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if P L then (1 : ℝ) else 0)) ^ 2
      ≤ prob (flagWeight b ell W) (flagAgree b ell W P) := by
  classical
  rw [prob_flagWeight]
  refine le_trans (le_avgOn_flagTriples_agree hb hW hUW hU P hP)
    (le_of_eq (avgOn_congr _ fun t ht => ?_).symm)
  simp only [flagAgree, Finset.mem_filter]
  by_cases h1 : P t.2.1 <;> by_cases h2 : P t.2.2 <;> simp [ht, h1, h2]

open Boolean Grassmann
open Classical in
/-- **The first key inequality.**  For a family of subspaces `W_i ≤ W`, each of codimension `s`
and pairwise meeting in codimension `2s`, carrying properties `P i` that force containment in
`W_i` and each holding with probability at least `ρ` over `Gr(W,ℓ)`, the privatized agreement
events have total mass at least

    m·(2^{sb}·ρ² - (m-1)·2^{-2s(2ℓ-b)}) .

At `ρ = 2^{-s(ℓ+1)}·τ`, which `le_avgOn_zoom_below` supplies from an agreement of `τ` inside
`Gr(W_i,ℓ)`, the first term is `2^{-s(2ℓ-b)}·τ²·2^{-2s}`, the paper's figure up to the constant
`2^{-2s} ≥ 2^{-2r}`. -/
theorem keyOne_mass {s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (P : ι → GrVertex ell V → Prop)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W)
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W)
    (hP : ∀ i, ∀ L : GrVertex ell V, P i L → (L : Submodule F2 V) ≤ Wi i)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if P i L then (1 : ℝ) else 0)) :
    (I.card : ℝ) * (2 ^ (s * b) * ρ ^ 2
        - (I.card - 1) * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
      ≤ prob (flagWeight b ell W)
          (I.biUnion fun i => flagAgree b ell W (P i)
            ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i) := by
  classical
  refine prob_biUnion_private_ge_const (flagWeight_nonneg b ell W) I
    (fun i => flagBelow b ell W (Wi i)) (fun i => flagAgree b ell W (P i)) ?_ ?_ ?_
  · -- `S i ⊆ E i`
    intro i _ t ht
    obtain ⟨htf, h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨htf, hP i _ h1, hP i _ h2⟩
  · -- the lower bound on `Pr[S i]`
    intro i hi
    refine le_trans ?_ (le_prob_flagAgree (c := s) hb hW (hWiW i hi) (hcodim i hi) (P i) (hP i))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 (hρ i hi) 2) (by positivity)
  · -- the upper bound on `Pr[E i ∩ E j]`
    intro i hi j hj hij
    rw [flagBelow_inter]
    refine prob_flagBelow_le (c := 2 * s) hb hW (le_trans inf_le_left (hWiW i hi)) ?_
    exact hmeet i hi j hj hij

open Boolean Grassmann
open Classical in
/-- The privatized union sits inside the agreement event, so its mass bounds the nested
agreement average from below. -/
theorem keyOne_le_avgOn_agree {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (P : ι → GrVertex ell V → Prop)
    (A : GrVertex b V → GrVertex ell V → GrVertex ell V → Prop)
    (hSA : ∀ i ∈ I, ∀ t ∈ flagAgree b ell W (P i), A t.1 t.2.1 t.2.2) :
    prob (flagWeight b ell W)
        (I.biUnion fun i => flagAgree b ell W (P i)
          ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i)
      ≤ Probability.avgOn (zoom b (⊥ : Submodule F2 V) W) (fun Lp =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ =>
              if A Lp L₁ L₂ then (1 : ℝ) else 0))) := by
  classical
  rw [prob_flagWeight, ← avgOn_flagTriples_eq hb hW
    (fun Lp L₁ L₂ => if A Lp L₁ L₂ then (1 : ℝ) else 0)]
  refine ThreeLin.avgOn_le_avgOn _ fun t ht => ?_
  by_cases hmem : t ∈ I.biUnion fun i => flagAgree b ell W (P i)
      ∩ privatePart I (fun i => flagBelow b ell W (Wi i)) i
  · obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.1 hmem
    rw [ite_eq_left hmem, ite_eq_left (hSA i hi t (Finset.mem_inter.1 hti).1)]
  · rw [ite_eq_right hmem]
    positivity

open Boolean Grassmann
open Classical in
/-- **The local agreement bound.**  Combining `keyOne_mass` with the containment of the
privatized union in the agreement event: the nested agreement average over `W` (the `W`-relative
form of `agr_b`) is at least the mass given by the first key inequality.

The small-intersection agreement lemma (`agreement_smallIntersection`) turns this into a global
linear function on `W` (`exists_global_of_sunflower`). -/
theorem localAgreement {s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (P : ι → GrVertex ell V → Prop)
    (A : GrVertex b V → GrVertex ell V → GrVertex ell V → Prop)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W)
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W)
    (hP : ∀ i, ∀ L : GrVertex ell V, P i L → (L : Submodule F2 V) ≤ Wi i)
    (hSA : ∀ i ∈ I, ∀ t ∈ flagAgree b ell W (P i), A t.1 t.2.1 t.2.2)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if P i L then (1 : ℝ) else 0)) :
    (I.card : ℝ) * (2 ^ (s * b) * ρ ^ 2
        - (I.card - 1) * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
      ≤ Probability.avgOn (zoom b (⊥ : Submodule F2 V) W) (fun Lp =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ =>
              if A Lp L₁ L₂ then (1 : ℝ) else 0))) :=
  le_trans (keyOne_mass hb hW I Wi P hWiW hcodim hmeet hP hρ0 hρ)
    (keyOne_le_avgOn_agree hb hW I Wi P A hSA)

/-! ## Choosing the number of petals

`keyOne_mass` gives `m·(c - (m-1)·d)`, which is negative for large `m` and zero for `m = 0`.
The sunflower supplies as many petals as asked for, so `m` is a free parameter and the only
question is how to choose it.  Taking `m ≈ c/(2d)` — half the point where the privatization cost
would eat the whole first term — gives `c²/(8d)`, and in the application `c = 2^{sb}ρ²` and
`d = 2^{2sb-4sℓ}` make that a constant.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- If the privatization cost is at most half the first term, the mass is at least `m·c/2`. -/
theorem le_mul_sub_of_le_half {c d : ℝ} (hd : 0 ≤ d) (m : ℕ) (hm : (m : ℝ) * d ≤ c / 2) :
    (m : ℝ) * (c / 2) ≤ (m : ℝ) * (c - ((m : ℝ) - 1) * d) := by
  have h1 : ((m : ℝ) - 1) * d ≤ (m : ℝ) * d := by nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

omit [Finite V] [Module.Finite F2 V] in
/-- A positive natural number within a factor two of any real `X ≥ 1`. -/
theorem exists_floor_between {X : ℝ} (hX : 1 ≤ X) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ∧ X / 2 ≤ (m : ℝ) := by
  refine ⟨⌊X⌋₊, Nat.floor_pos.2 hX, Nat.floor_le (by linarith), ?_⟩
  have h1 : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.2 hX
  have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  linarith

omit [Finite V] [Module.Finite F2 V] in
/-- **The choice of `m`.**  When the first term dominates the privatization cost by a factor two,
some positive `m ≤ c/(2d)` makes the bound of the first key inequality at least `c²/(8d)`. -/
theorem exists_petal_count {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hbig : 2 * d ≤ c) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ c / (2 * d) ∧
      c ^ 2 / (8 * d) ≤ (m : ℝ) * (c - ((m : ℝ) - 1) * d) := by
  have hXge : (1 : ℝ) ≤ c / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hmpos, hmle, hmge⟩ := exists_floor_between hXge
  refine ⟨m, hmpos, hmle, ?_⟩
  have hmd : (m : ℝ) * d ≤ c / 2 := by
    rw [le_div_iff₀ (by positivity)] at hmle
    linarith
  refine le_trans ?_ (le_mul_sub_of_le_half (le_of_lt hd) m hmd)
  -- `m ≥ c/(4d)`, so `m·(c/2) ≥ c²/(8d)`
  have hm4 : c / (4 * d) ≤ (m : ℝ) := by
    refine le_trans (le_of_eq ?_) hmge
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * d)] at hm4
  nlinarith [hm4, hc, hd]

/-! ## The gap condition holds for large `ℓ`

`exists_petals_le_agrTOn` needs `2d ≤ c`.  At `b = ℓ/10` and `ρ = 2^{-s(ℓ+1)}τ` this reduces to a
comparison of exponents: `2^{2s(ℓ+1)+1} ≤ τ²·2^{3sb+4s(ℓ-b)}`, whose right exponent grows like
`3.9·sℓ` against the left's `2sℓ`.  So it holds once `ℓ` passes a threshold depending only on
`τ`, uniformly in `s ≥ 1`, since the surplus `1.9·sℓ` is monotone in `s`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- The exponent comparison, with the two products replaced by variables. -/
theorem gap_exponent_linear {s q N P Q : ℕ} (_hs : 1 ≤ s) (hqN : N + 3 ≤ q)
    (hP1 : s ≤ P) (hP2 : q ≤ P) :
    20 * P + 2 * Q + 2 * s + 1 + N ≤ 39 * P + 4 * Q := by
  omega

omit [Finite V] [Module.Finite F2 V] in
/-- **The exponent comparison.**  At `b = ℓ/10`, the surplus is `≈ 1.9·sℓ`. -/
theorem gap_exponent (s ell N : ℕ) (hs : 1 ≤ s) (hell : 10 * (N + 4) ≤ ell) :
    2 * s * (ell + 1) + 1 + N ≤ 3 * s * (ell / 10) + 4 * s * (ell - ell / 10) := by
  obtain ⟨q, t, htlt, rfl⟩ : ∃ q t, t < 10 ∧ ell = 10 * q + t :=
    ⟨ell / 10, ell % 10, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod ell 10).symm⟩
  have hdiv : (10 * q + t) / 10 = q := by omega
  have hsub : 10 * q + t - q = 9 * q + t := by omega
  rw [hdiv, hsub]
  have hqN : N + 3 ≤ q := by omega
  have hL : 2 * s * (10 * q + t + 1) + 1 + N
      = 20 * (s * q) + 2 * (s * t) + 2 * s + 1 + N := by ring
  have hR : 3 * s * q + 4 * s * (9 * q + t) = 39 * (s * q) + 4 * (s * t) := by ring
  rw [hL, hR]
  exact gap_exponent_linear hs hqN (Nat.le_mul_of_pos_right s (by omega))
    (Nat.le_mul_of_pos_left q (by omega))

omit [Finite V] [Module.Finite F2 V] in
/-- Turning the exponent comparison into the real inequality. -/
theorem pow_le_mul_pow {τ : ℝ} {k K N : ℕ} (hτ : 1 ≤ τ ^ 2 * 2 ^ N) (hkK : k + N ≤ K) :
    (2 : ℝ) ^ k ≤ τ ^ 2 * 2 ^ K := by
  have h1 : (2 : ℝ) ^ K = 2 ^ N * 2 ^ (K - N) := by
    rw [← pow_add]
    congr 1
    omega
  calc (2 : ℝ) ^ k ≤ 2 ^ (K - N) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 1 * 2 ^ (K - N) := (one_mul _).symm
    _ ≤ (τ ^ 2 * 2 ^ N) * 2 ^ (K - N) := mul_le_mul_of_nonneg_right hτ (by positivity)
    _ = τ ^ 2 * 2 ^ K := by rw [h1]; ring

omit [Finite V] [Module.Finite F2 V] in
/-- A scale at which `τ² ` is at least `2^{-N}`.  For `τ > 0` such an `N` always exists. -/
theorem exists_pow_ge_inv_sq {τ : ℝ} (hτ : 0 < τ) : ∃ N : ℕ, 1 ≤ τ ^ 2 * 2 ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ ^ 2)
  refine ⟨N, ?_⟩
  have hlt : (1 : ℝ) / τ ^ 2 < 2 ^ N := by
    refine lt_of_lt_of_le hN ?_
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
  rw [div_lt_iff₀ (by positivity)] at hlt
  linarith

omit [Finite V] [Module.Finite F2 V] in
/-- **The gap condition.**  For `b = ℓ/10`, `ρ = τ/2^{s(ℓ+1)}` and `ℓ ≥ 10(N+4)`, where `N` is
any scale with `τ²·2^N ≥ 1`, the first term of the first key inequality dominates the
privatization cost by a factor two, uniformly in `s ≥ 1`. -/
theorem gap_condition {s ell N : ℕ} {τ : ℝ} (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hs : 1 ≤ s)
    (hell : 10 * (N + 4) ≤ ell) :
    2 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
        * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2)
      ≤ (2 : ℝ) ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2 := by
  set b := ell / 10 with hb
  have hL : 2 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2)
      = 2 / (2 : ℝ) ^ (2 * s * b + 2 * (2 * s * (ell - b))) := by
    rw [pow_add, div_pow, one_pow, ← pow_mul]
    field_simp
    congr 1
    ring
  have hR : (2 : ℝ) ^ (s * b) * (τ / 2 ^ (s * (ell + 1))) ^ 2
      = (2 ^ (s * b) * τ ^ 2) / (2 : ℝ) ^ (2 * (s * (ell + 1))) := by
    rw [div_pow, ← pow_mul]
    ring
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have hkey : (2 : ℝ) ^ (2 * s * (ell + 1) + 1)
      ≤ τ ^ 2 * 2 ^ (3 * s * b + 4 * s * (ell - b)) :=
    pow_le_mul_pow hτN (gap_exponent s ell N hs hell)
  have hlhs : (2 : ℝ) * 2 ^ (2 * (s * (ell + 1))) = 2 ^ (2 * s * (ell + 1) + 1) := by
    rw [pow_succ]
    have : 2 * (s * (ell + 1)) = 2 * s * (ell + 1) := by ring
    rw [this]
    ring
  have hrhs : (2 : ℝ) ^ (s * b) * τ ^ 2 * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
      = τ ^ 2 * 2 ^ (3 * s * b + 4 * s * (ell - b)) := by
    have he : s * b + (2 * s * b + 2 * (2 * s * (ell - b))) = 3 * s * b + 4 * s * (ell - b) := by
      ring
    calc (2 : ℝ) ^ (s * b) * τ ^ 2 * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        = τ ^ 2 * (2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))) := by ring
      _ = τ ^ 2 * 2 ^ (s * b + (2 * s * b + 2 * (2 * s * (ell - b)))) := by rw [← pow_add]
      _ = τ ^ 2 * 2 ^ (3 * s * b + 4 * s * (ell - b)) := by rw [he]
  rw [hlhs, hrhs]
  exact hkey

/-! ## The bound of the first key inequality is independent of `ℓ`

The bound `c²/(8d)` looks as if it depended on `ℓ`, but the `ℓ`-dependence cancels: the `2^{4sℓ}`
gained from the privatization denominator exactly matches the `2^{-4sℓ}` of `ρ²`.  What is left
is `τ⁴/(8·2^{4s})`.

This is needed because the small-intersection agreement lemma is stated as
`∃ ℓ₀, ∀ ℓ ≥ ℓ₀, …` for a *fixed* `δ`, so it cannot be applied to a `δ` depending on `ℓ`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- `4sb + 4s(ℓ-b) = 4sℓ`, the cancellation behind the previous claim. -/
theorem keyOne_exponent (s ell b : ℕ) (hb : b ≤ ell) :
    4 * s * b + 4 * s * (ell - b) = 4 * s * ell := by
  have h1 : s * (ell - b) + s * b = s * ell := by
    rw [← Nat.mul_add]
    congr 1
    omega
  calc 4 * s * b + 4 * s * (ell - b) = 4 * (s * (ell - b) + s * b) := by ring
    _ = 4 * (s * ell) := by rw [h1]
    _ = 4 * s * ell := by ring

omit [Finite V] [Module.Finite F2 V] in
/-- **The bound of the first key inequality is `τ⁴/(8·2^{4s})`.** -/
theorem keyOne_bound_eq (s ell : ℕ) (τ : ℝ) :
    ((2 : ℝ) ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
        / (8 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
          * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
      = τ ^ 4 / (8 * 2 ^ (4 * s)) := by
  set b := ell / 10 with hbdef
  have hb : b ≤ ell := Nat.div_le_self ell 10
  have hL : ((2 : ℝ) ^ (s * b) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
      = τ ^ 4 * 2 ^ (2 * (s * b)) / 2 ^ (4 * (s * (ell + 1))) := by
    rw [div_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  have hR : 8 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2)
      = 8 / 2 ^ (2 * s * b + 2 * (2 * s * (ell - b))) := by
    rw [pow_add, div_pow, one_pow, ← pow_mul]
    field_simp
    congr 1
    ring
  have hE : 2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b))) + 4 * s
      = 4 * (s * (ell + 1)) := by
    have h := keyOne_exponent s ell b hb
    calc 2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b))) + 4 * s
        = (4 * s * b + 4 * s * (ell - b)) + 4 * s := by ring
      _ = 4 * s * ell + 4 * s := by rw [h]
      _ = 4 * (s * (ell + 1)) := by ring
  rw [hL, hR, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  calc τ ^ 4 * 2 ^ (2 * (s * b)) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        * (8 * (2 : ℝ) ^ (4 * s))
      = 8 * (τ ^ 4 * (2 ^ (2 * (s * b)) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
          * 2 ^ (4 * s))) := by ring
    _ = 8 * (τ ^ 4 * (2 : ℝ) ^ (2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b))) + 4 * s)) := by
        rw [← pow_add, ← pow_add]
    _ = 8 * (τ ^ 4 * (2 : ℝ) ^ (4 * (s * (ell + 1)))) := by rw [hE]
    _ = τ ^ 4 * (2 ^ (4 * (s * (ell + 1))) * 8) := by ring

omit [Finite V] [Module.Finite F2 V] in
/-- **A factor two better than `exists_petal_count`.**  Taking `m = ⌊c/(2d)⌋` rather than
settling for `m ≥ c/(4d)` gives `c²/(4d) - c/2` in place of `c²/(8d)`.

The subtracted `c/2` is the cost of the floor and is negligible in the application, where
`c/(2d)` is of order `2^{s(2ℓ-b)}`.  Keeping this correction explicit preserves the leading
constant required by the list-decoding bound. -/
theorem exists_petal_count_sharp {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hbig : 2 * d ≤ c) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ c / (2 * d) ∧
      c ^ 2 / (4 * d) - c / 2 ≤ (m : ℝ) * (c - ((m : ℝ) - 1) * d) := by
  have hXge : (1 : ℝ) ≤ c / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hXnn : (0 : ℝ) ≤ c / (2 * d) := by linarith
  have hmle : ((⌊c / (2 * d)⌋₊ : ℕ) : ℝ) ≤ c / (2 * d) := Nat.floor_le hXnn
  refine ⟨⌊c / (2 * d)⌋₊, Nat.floor_pos.2 hXge, hmle, ?_⟩
  have hmd : ((⌊c / (2 * d)⌋₊ : ℕ) : ℝ) * d ≤ c / 2 := by
    rw [le_div_iff₀ (by positivity)] at hmle
    linarith
  refine le_trans ?_ (le_mul_sub_of_le_half (le_of_lt hd) _ hmd)
  have hfl : c / (2 * d) < ((⌊c / (2 * d)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub : c / (2 * d) - 1 ≤ ((⌊c / (2 * d)⌋₊ : ℕ) : ℝ) := by linarith
  calc c ^ 2 / (4 * d) - c / 2 = (c / (2 * d) - 1) * (c / 2) := by
        field_simp
        ring
    _ ≤ ((⌊c / (2 * d)⌋₊ : ℕ) : ℝ) * (c / 2) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)

omit [Finite V] [Module.Finite F2 V] in
/-- **The bound of the first key inequality at the sharp transfer.**  With `ρ = τ/(2·2^{sℓ})`
(from `le_avgOn_zoom_of_avgOn_below_sharp`) and the sharp petal count `c²/(4d)`, the output is

    δ  =  τ⁴/64 ,

independent of both `ℓ` and `s`, as required by the threshold recursion. -/
theorem keyOne_bound_eq_sharp (s ell : ℕ) (τ : ℝ) :
    ((2 : ℝ) ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2) ^ 2
        / (4 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
          * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
      = τ ^ 4 / 64 := by
  set b := ell / 10 with hbdef
  have hb : b ≤ ell := Nat.div_le_self ell 10
  have hLHS : ((2 : ℝ) ^ (s * b) * (τ / (2 * 2 ^ (s * ell))) ^ 2) ^ 2
      / (4 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2))
      = τ ^ 4 * 2 ^ (2 * (s * b)) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        / (16 * (2 : ℝ) ^ (4 * (s * ell)) * 4) := by
    have e1 : ((2 : ℝ) * 2 ^ (s * ell)) ^ 2 = 4 * 2 ^ (2 * (s * ell)) := by
      rw [mul_pow, ← pow_mul, show 2 * (s * ell) = s * ell * 2 from by ring]
      norm_num
    have e2 : (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2
        = 1 / 2 ^ (2 * (2 * s * (ell - b))) := by
      rw [div_pow, one_pow, ← pow_mul, show 2 * (2 * s * (ell - b)) = 2 * s * (ell - b) * 2 from
        by ring]
    rw [div_pow, e1, e2, pow_add]
    field_simp
    ring
  rw [hLHS, div_eq_div_iff (by positivity) (by norm_num)]
  have hexp : 2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b))) = 4 * (s * ell) := by
    have h := keyOne_exponent s ell b hb
    calc 2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b)))
        = 4 * s * b + 4 * s * (ell - b) := by ring
      _ = 4 * s * ell := h
      _ = 4 * (s * ell) := by ring
  calc τ ^ 4 * 2 ^ (2 * (s * b)) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b))) * 64
      = τ ^ 4 * 2 ^ (2 * (s * b) + (2 * s * b + 2 * (2 * s * (ell - b)))) * 64 := by ring
    _ = τ ^ 4 * 2 ^ (4 * (s * ell)) * 64 := by rw [hexp]
    _ = τ ^ 4 * (16 * (2 : ℝ) ^ (4 * (s * ell)) * 4) := by ring

omit [Finite V] [Module.Finite F2 V] in
/-- **The floor correction, absorbed.**  `exists_petal_count_sharp` gives `c²/(4d) - c/2`; when
`c/(2d) ≥ 100` the subtracted term costs only a hundredth, leaving `99c²/(400d)`.

In the application `c/(2d)` is of order `2^{s(2ℓ-b)}`, so the hypothesis holds; the constant
`99/400` is the one that enters the list threshold `betaVal`. -/
theorem exists_petal_count_sharp' {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hbig : 100 * (2 * d) ≤ c) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ c / (2 * d) ∧
      99 * c ^ 2 / (400 * d) ≤ (m : ℝ) * (c - ((m : ℝ) - 1) * d) := by
  obtain ⟨m, hm0, hmle, hmass⟩ := exists_petal_count_sharp hc hd (by linarith)
  refine ⟨m, hm0, hmle, le_trans ?_ hmass⟩
  -- `c²/(4d) - c/2 ≥ 99c²/(400d)` is `c ≥ 200d`
  have key : c ^ 2 / (4 * d) - c / 2 - 99 * c ^ 2 / (400 * d)
      = (c ^ 2 - 200 * c * d) / (400 * d) := by
    field_simp
    ring
  have hnn : (0 : ℝ) ≤ (c ^ 2 - 200 * c * d) / (400 * d) := by
    refine div_nonneg ?_ (by positivity)
    nlinarith [hbig, hc]
  linarith [key, hnn]

/-! ## The petal count is explicitly bounded

`exists_petal_count` produces `m` with `m ≤ c/(2d)`; the size the sunflower must be given is
`(r+1)·(b·(m·2^r)^r)`, and `card_mList_le` compares that with `2^{8r²ℓ}`.  So the bound on `m`
has to be explicit.  With `b = ℓ/10`, `ρ = τ/2^{s(ℓ+1)}` and `τ ≤ 1`,

    c/(2d) = τ²·2^{4sℓ - sb - 2s - 1}  ≤  2^{2sℓ} ,

so `(m·2^r)^r ≤ 2^{2rsℓ + r²} ≤ 2^{8r²ℓ}` once `s ≤ r`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- The exponent comparison behind the petal bound, with the products cleared. -/
theorem petal_exponent_linear {A P Q s : ℕ} (h : A + P = Q) :
    3 * P + 4 * A ≤ 4 * Q + 2 * s + 1 := by omega

omit [Finite V] [Module.Finite F2 V] in
/-- `3sb + 4s(ℓ-b) ≤ 4sℓ + 2s + 1`, i.e. `4sℓ - sb ≤ 4sℓ + 2s + 1`. -/
theorem petal_exponent (s ell b : ℕ) (hb : b ≤ ell) :
    3 * s * b + 4 * s * (ell - b) ≤ 4 * s * ell + 2 * s + 1 := by
  have h1 : s * (ell - b) + s * b = s * ell := by
    rw [← Nat.mul_add]
    congr 1
    omega
  calc 3 * s * b + 4 * s * (ell - b) = 3 * (s * b) + 4 * (s * (ell - b)) := by ring
    _ ≤ 4 * (s * ell) + 2 * s + 1 := petal_exponent_linear h1
    _ = 4 * s * ell + 2 * s + 1 := by ring

omit [Finite V] [Module.Finite F2 V] in
/-- **`c/(2d) ≤ 2^{2sℓ}`**, the explicit bound on the petal count. -/
theorem petal_count_bound {s ell : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (2 : ℝ) ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
        / (2 * (1 / 2 ^ (2 * s * (ell / 10))
          * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
      ≤ 2 ^ (2 * s * ell) := by
  set b := ell / 10 with hbdef
  have hb : b ≤ ell := Nat.div_le_self ell 10
  have hL : (2 : ℝ) ^ (s * b) * (τ / 2 ^ (s * (ell + 1))) ^ 2
      = (2 ^ (s * b) * τ ^ 2) / (2 : ℝ) ^ (2 * (s * (ell + 1))) := by
    rw [div_pow, ← pow_mul]
    ring
  have hR : 2 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2)
      = 2 / (2 : ℝ) ^ (2 * s * b + 2 * (2 * s * (ell - b))) := by
    rw [pow_add, div_pow, one_pow, ← pow_mul]
    field_simp
    congr 1
    ring
  rw [hL, hR, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hnum : (2 : ℝ) ^ (s * b) * τ ^ 2 * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
      = τ ^ 2 * 2 ^ (3 * s * b + 4 * s * (ell - b)) := by
    have he : s * b + (2 * s * b + 2 * (2 * s * (ell - b)))
        = 3 * s * b + 4 * s * (ell - b) := by ring
    calc (2 : ℝ) ^ (s * b) * τ ^ 2 * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        = τ ^ 2 * (2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))) := by ring
      _ = τ ^ 2 * 2 ^ (s * b + (2 * s * b + 2 * (2 * s * (ell - b)))) := by rw [← pow_add]
      _ = τ ^ 2 * 2 ^ (3 * s * b + 4 * s * (ell - b)) := by rw [he]
  have hden : (2 : ℝ) ^ (2 * s * ell) * 2 * 2 ^ (2 * (s * (ell + 1)))
      = 2 ^ (4 * s * ell + 2 * s + 1) := by
    have he : 4 * s * ell + 2 * s + 1 = 2 * s * ell + (2 * (s * (ell + 1)) + 1) := by ring
    rw [he, pow_add, pow_add, pow_one]
    ring
  rw [hnum, div_le_iff₀ (by positivity), hden]
  have hmono : (2 : ℝ) ^ (3 * s * b + 4 * s * (ell - b))
      ≤ 2 ^ (4 * s * ell + 2 * s + 1) :=
    pow_le_pow_right₀ (by norm_num) (petal_exponent s ell b hb)
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith
  calc τ ^ 2 * (2 : ℝ) ^ (3 * s * b + 4 * s * (ell - b))
      ≤ 1 * 2 ^ (3 * s * b + 4 * s * (ell - b)) :=
        mul_le_mul_of_nonneg_right hτsq (by positivity)
    _ = 2 ^ (3 * s * b + 4 * s * (ell - b)) := one_mul _
    _ ≤ 2 ^ (4 * s * ell + 2 * s + 1) := hmono

/-! ## The petal count in closed form

The proof of the claim `∃ i, f|_{W_i} = g_i` (`UniqueGames.DKKMS.ListDecoding.Moreover`) compares
`m` with `2^{s(2ℓ-b)}`, so the bound `m ≤ c/(2d)` has to be written with that exponent.  As with
`keyOne_bound_eq`, the `ℓ`-dependence mostly cancels: `c/(2d) = τ²·2^{s(2ℓ-b)}/2^{2s+1}`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- The exponent identity behind `petal_count_eq`.  Writing `ℓ = b + t` clears the truncated
subtractions and leaves a polynomial identity. -/
theorem petal_count_exponent (s ell b : ℕ) (hb : b ≤ ell) :
    s * b + (2 * s * b + 2 * (2 * s * (ell - b))) + (2 * s + 1)
      = s * (2 * ell - b) + (2 * (s * (ell + 1)) + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, ell = b + t := ⟨ell - b, by omega⟩
  rw [show b + t - b = t from by omega, show 2 * (b + t) - b = b + 2 * t from by omega]
  ring

omit [Finite V] [Module.Finite F2 V] in
/-- **`c/(2d) = τ²·2^{s(2ℓ-b)}/2^{2s+1}`.** -/
theorem petal_count_eq (s ell : ℕ) (τ : ℝ) :
    (2 : ℝ) ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
        / (2 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
          * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
      = τ ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) / 2 ^ (2 * s + 1) := by
  set b := ell / 10 with hbdef
  have hb : b ≤ ell := Nat.div_le_self ell 10
  have hLHS : (2 : ℝ) ^ (s * b) * (τ / 2 ^ (s * (ell + 1))) ^ 2
      / (2 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2))
      = τ ^ 2 * 2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        / ((2 : ℝ) ^ (2 * (s * (ell + 1))) * 2) := by
    rw [div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul, pow_add]
    field_simp
    ring
  rw [hLHS, div_eq_div_iff (by positivity) (by positivity)]
  calc τ ^ 2 * 2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b))) * (2 : ℝ) ^ (2 * s + 1)
      = τ ^ 2 * 2 ^ (s * b + (2 * s * b + 2 * (2 * s * (ell - b))) + (2 * s + 1)) := by
        ring
    _ = τ ^ 2 * 2 ^ (s * (2 * ell - b) + (2 * (s * (ell + 1)) + 1)) := by
        rw [petal_count_exponent s ell b hb]
    _ = τ ^ 2 * 2 ^ (s * (2 * ell - b)) * ((2 : ℝ) ^ (2 * (s * (ell + 1))) * 2) := by
        ring

omit [Finite V] [Module.Finite F2 V] in
/-- `3sb + 4s(ℓ-b) = s(2ℓ-b) + 2sℓ`, the exponent behind `petal_count_eq_sharp`. -/
theorem petal_count_exponent_sharp (s ell b : ℕ) (hb : b ≤ ell) :
    3 * s * b + 4 * s * (ell - b) = s * (2 * ell - b) + 2 * (s * ell) := by
  obtain ⟨t, rfl⟩ : ∃ t, ell = b + t := ⟨ell - b, by omega⟩
  rw [show b + t - b = t from by omega, show 2 * (b + t) - b = b + 2 * t from by omega]
  ring

omit [Finite V] [Module.Finite F2 V] in
/-- **`c/(2d) = τ²·2^{s(2ℓ-b)}/8` at the sharp transfer.**  So the hypothesis of
`exists_petal_count_sharp'` — that `c/(2d) ≥ 100` — is just `τ²·2^{s(2ℓ-b)} ≥ 800`. -/
theorem petal_count_eq_sharp (s ell : ℕ) (τ : ℝ) :
    (2 : ℝ) ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2
        / (2 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
          * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
      = τ ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) / 8 := by
  set b := ell / 10 with hbdef
  have hb : b ≤ ell := Nat.div_le_self ell 10
  have hLHS : (2 : ℝ) ^ (s * b) * (τ / (2 * 2 ^ (s * ell))) ^ 2
      / (2 * (1 / (2 : ℝ) ^ (2 * s * b) * (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2))
      = τ ^ 2 * 2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b)))
        / (8 * (2 : ℝ) ^ (2 * (s * ell))) := by
    have e1 : ((2 : ℝ) * 2 ^ (s * ell)) ^ 2 = 4 * 2 ^ (2 * (s * ell)) := by
      rw [mul_pow, ← pow_mul, show 2 * (s * ell) = s * ell * 2 from by ring]
      norm_num
    have e2 : (1 / (2 : ℝ) ^ (2 * s * (ell - b))) ^ 2
        = 1 / 2 ^ (2 * (2 * s * (ell - b))) := by
      rw [div_pow, one_pow, ← pow_mul, show 2 * (2 * s * (ell - b)) = 2 * s * (ell - b) * 2 from
        by ring]
    rw [div_pow, e1, e2, pow_add]
    field_simp
    ring
  rw [hLHS, div_eq_div_iff (by positivity) (by norm_num)]
  have hexp : s * b + (2 * s * b + 2 * (2 * s * (ell - b)))
      = s * (2 * ell - b) + 2 * (s * ell) := by
    have h := petal_count_exponent_sharp s ell b hb
    calc s * b + (2 * s * b + 2 * (2 * s * (ell - b)))
        = 3 * s * b + 4 * s * (ell - b) := by ring
      _ = s * (2 * ell - b) + 2 * (s * ell) := h
  calc τ ^ 2 * 2 ^ (s * b) * 2 ^ (2 * s * b + 2 * (2 * s * (ell - b))) * 8
      = τ ^ 2 * 2 ^ (s * b + (2 * s * b + 2 * (2 * s * (ell - b)))) * 8 := by ring
    _ = τ ^ 2 * 2 ^ (s * (2 * ell - b) + 2 * (s * ell)) * 8 := by rw [hexp]
    _ = τ ^ 2 * 2 ^ (s * (2 * ell - b)) * (8 * (2 : ℝ) ^ (2 * (s * ell))) := by ring

omit [Finite V] [Module.Finite F2 V] in
/-- The sharp petal count at `c = 2^{sb}·(τ/(2·2^{sℓ}))²` and `d = 2^{-2sb-4s(ℓ-b)}`, with
`b = ℓ/10`: when `τ²·2^{s(2ℓ-b)} ≥ 800` there is a positive count at most `τ²·2^{s(2ℓ-b)}/8`
whose mass is at least `99τ⁴/6400`, a bound independent of `ℓ` and `s`. -/
theorem exists_petal_count_num_sharp (ell s : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hbig : 800 ≤ τ ^ 2 * 2 ^ (s * (2 * ell - ell / 10))) :
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ τ ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) / 8 ∧
      99 * τ ^ 4 / 6400
        ≤ (m : ℝ) * ((2 : ℝ) ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2
            - ((m : ℝ) - 1) * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
              * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
  have hcpos : (0 : ℝ) < 2 ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2 := by positivity
  have hdpos : (0 : ℝ) < 1 / 2 ^ (2 * s * (ell / 10))
      * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2 := by positivity
  have hratio := petal_count_eq_sharp s ell τ
  have hge : (100 : ℝ) ≤ 2 ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2
      / (2 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
        * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
    rw [hratio]
    linarith
  have hbig' : 100 * (2 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
      * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
      ≤ 2 ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hge
    linarith
  obtain ⟨m, hm0, hmle, hmass⟩ := exists_petal_count_sharp' hcpos hdpos hbig'
  refine ⟨m, hm0, ?_, ?_⟩
  · rw [← hratio]
    exact hmle
  · refine le_trans (le_of_eq ?_) hmass
    have hkey := keyOne_bound_eq_sharp s ell τ
    rw [show (99 : ℝ) * (2 ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2) ^ 2
        / (400 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
          * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))
        = 99 / 100 * ((2 ^ (s * (ell / 10)) * (τ / (2 * 2 ^ (s * ell))) ^ 2) ^ 2
            / (4 * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
              * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2))) from by
        field_simp; ring, hkey]
    ring

/-! ## A petal count valid for every codimension at once

The count `m` that `exists_petal_count` produces depends on the sunflower's codimension `s`,
which is only known after the sunflower is found, while the sunflower lemma has to be told in
advance how many petals to produce.  Since `s` is confined to `[1, r]`, taking the largest count
needed over that range gives a single `M` to demand.  Extracting a subset of size exactly `m(s)`
afterwards is done in `UniqueGames.DKKMS.ListDecoding.Petals`.

Both statements below are `V`-free, so `M` can be chosen before the ambient space.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- The petal count for a single codimension, stated numerically so that it does not mention the
ambient space. -/
theorem exists_petal_count_num (ell s N : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hs : 1 ≤ s)
    (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 2 ^ (2 * s * ell) ∧
      (m : ℝ) ≤ 2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
        / (2 * (1 / 2 ^ (2 * s * (ell / 10))
          * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) ∧
      (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
          / (8 * (1 / 2 ^ (2 * s * (ell / 10))
            * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
        ≤ (m : ℝ) * (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
            - ((m : ℝ) - 1) * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
  have hcpos : (0 : ℝ) < 2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2 := by positivity
  have hdpos : (0 : ℝ) < 1 / 2 ^ (2 * s * (ell / 10))
      * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2 := by positivity
  obtain ⟨m, hm0, hmle, hmass⟩ := exists_petal_count hcpos hdpos (gap_condition hτN hs hell)
  exact ⟨m, hm0, le_trans hmle (petal_count_bound hτ hτ1), hmle, hmass⟩

omit [Finite V] [Module.Finite F2 V] in
/-- **One petal count for all codimensions `1 ≤ s ≤ r`.**  Demand `M` petals from the sunflower;
whatever codimension it returns, a subset of size `m(s) ≤ M` realizes the bound of the first key
inequality. -/
theorem exists_uniform_petal_count (ell N r : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 1 ∧ ∀ s, 1 ≤ s → s ≤ r →
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
        (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
            / (8 * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
          ≤ (m : ℝ) * (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
              - ((m : ℝ) - 1) * (1 / 2 ^ (2 * s * (ell / 10))
                * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
  classical
  have h : ∀ s ∈ Finset.Icc 1 r, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 2 ^ (2 * s * ell) ∧
      (m : ℝ) ≤ 2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
        / (2 * (1 / 2 ^ (2 * s * (ell / 10))
          * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) ∧
      (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
          / (8 * (1 / 2 ^ (2 * s * (ell / 10))
            * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
        ≤ (m : ℝ) * (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
            - ((m : ℝ) - 1) * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
    intro s hs
    exact exists_petal_count_num ell s N τ hτ hτ1 (Finset.mem_Icc.1 hs).1 hτN hell
  choose! mf hmf0 hmfle hmfsharp hmf using h
  have hsuple : (Finset.Icc 1 r).sup mf ≤ 2 ^ (2 * r * ell) := by
    refine Finset.sup_le fun s hs => ?_
    have h1 : mf s ≤ 2 ^ (2 * s * ell) := by exact_mod_cast hmfle s hs
    refine le_trans h1 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 2 (Finset.mem_Icc.1 hs).2)
  refine ⟨(Finset.Icc 1 r).sup mf + 1, by omega, ?_, fun s hs1 hsr => ?_⟩
  · have hcast : (((Finset.Icc 1 r).sup mf : ℕ) : ℝ) ≤ 2 ^ (2 * r * ell) := by
      exact_mod_cast hsuple
    push_cast
    linarith
  · have hmem : s ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨hs1, hsr⟩
    exact ⟨mf s, hmf0 s hmem, le_trans (Finset.le_sup hmem) (by omega), hmf s hmem⟩

open Classical in
/-- **One petal count for every `(i, s)` in `[1,r]²`.**

The petal count depends on the petals' own threshold `τ_i` as well as on the codimension `s`, and
both indices are revealed only after the sunflower is found: `s` by the sunflower corollary
(Corollary after the Sunflower Lemma for linear spaces, §3.4), `i` by the codimension pigeonhole
inside it.  Since both range over `[1,r]`, taking the `Finset.sup` over the finite square gives
one `M` to demand. -/
theorem exists_uniform_petal_count_vec (ell N r : ℕ) (τv : ℕ → ℝ)
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i) (hle1 : ∀ i, 1 ≤ i → i ≤ r → τv i ≤ 1)
    (hNv : ∀ i, 1 ≤ i → i ≤ r → 1 ≤ τv i ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 1 ∧
      ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
        ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
          (m : ℝ) ≤ 2 ^ (s * (ell / 10)) * (τv i / 2 ^ (s * (ell + 1))) ^ 2
            / (2 * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) ∧
          (2 ^ (s * (ell / 10)) * (τv i / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
              / (8 * (1 / 2 ^ (2 * s * (ell / 10))
                * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
            ≤ (m : ℝ) * (2 ^ (s * (ell / 10)) * (τv i / 2 ^ (s * (ell + 1))) ^ 2
                - ((m : ℝ) - 1) * (1 / 2 ^ (2 * s * (ell / 10))
                  * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
  classical
  have h : ∀ p ∈ (Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r), ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ 2 ^ (2 * p.2 * ell) ∧
      (m : ℝ) ≤ 2 ^ (p.2 * (ell / 10)) * (τv p.1 / 2 ^ (p.2 * (ell + 1))) ^ 2
        / (2 * (1 / 2 ^ (2 * p.2 * (ell / 10))
          * (1 / 2 ^ (2 * p.2 * (ell - ell / 10))) ^ 2)) ∧
      (2 ^ (p.2 * (ell / 10)) * (τv p.1 / 2 ^ (p.2 * (ell + 1))) ^ 2) ^ 2
          / (8 * (1 / 2 ^ (2 * p.2 * (ell / 10))
            * (1 / 2 ^ (2 * p.2 * (ell - ell / 10))) ^ 2))
        ≤ (m : ℝ) * (2 ^ (p.2 * (ell / 10)) * (τv p.1 / 2 ^ (p.2 * (ell + 1))) ^ 2
            - ((m : ℝ) - 1) * (1 / 2 ^ (2 * p.2 * (ell / 10))
              * (1 / 2 ^ (2 * p.2 * (ell - ell / 10))) ^ 2)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.1 hp1
    obtain ⟨hs1, -⟩ := Finset.mem_Icc.1 hp2
    exact exists_petal_count_num ell p.2 N (τv p.1) (hpos p.1 hi1 hir) (hle1 p.1 hi1 hir)
      hs1 (hNv p.1 hi1 hir) hell
  choose! mf hmf0 hmfle hmfsharp hmf using h
  refine ⟨((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).sup mf + 1, by omega, ?_, ?_⟩
  · have hsuple : ((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).sup mf ≤ 2 ^ (2 * r * ell) := by
      refine Finset.sup_le fun p hp => ?_
      obtain ⟨-, hp2⟩ := Finset.mem_product.1 hp
      have h1 : mf p ≤ 2 ^ (2 * p.2 * ell) := by exact_mod_cast hmfle p hp
      refine le_trans h1 (Nat.pow_le_pow_right (by norm_num) ?_)
      exact Nat.mul_le_mul_right ell
        (Nat.mul_le_mul_left 2 (Finset.mem_Icc.1 hp2).2)
    have hcast : ((((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).sup mf : ℕ) : ℝ)
        ≤ 2 ^ (2 * r * ell) := by exact_mod_cast hsuple
    push_cast
    linarith
  · intro i hi1 hir s hs1 hsr
    have hmem : (i, s) ∈ (Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r) :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi1, hir⟩, Finset.mem_Icc.2 ⟨hs1, hsr⟩⟩
    refine ⟨mf (i, s), ?_, ?_, ?_, ?_⟩
    · exact hmf0 (i, s) hmem
    · exact (Finset.le_sup (f := mf) hmem).trans (Nat.le_succ _)
    · exact hmfsharp (i, s) hmem
    · exact hmf (i, s) hmem

open Classical in
/-- **The sharp uniform petal count.**  `exists_uniform_petal_count_vec` at the sharp
constants: one `M` for all `(i,s) ∈ [1,r]²`, with each count bounded both crudely (for the size
comparison against `2^{8r²ℓ}`) and sharply (for the proof of `∃ i, f|_{W_i} = g_i`). -/
theorem exists_uniform_petal_count_vec_sharp (ell r : ℕ) (τv : ℕ → ℝ)
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i) (hle1 : ∀ i, 1 ≤ i → i ≤ r → τv i ≤ 1)
    (hbig : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
      800 ≤ τv i ^ 2 * 2 ^ (s * (2 * ell - ell / 10))) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 1 ∧
      ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
        ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
          (m : ℝ) ≤ τv i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) / 8 ∧
          99 * τv i ^ 4 / 6400
            ≤ (m : ℝ) * ((2 : ℝ) ^ (s * (ell / 10)) * (τv i / (2 * 2 ^ (s * ell))) ^ 2
                - ((m : ℝ) - 1) * (1 / (2 : ℝ) ^ (2 * s * (ell / 10))
                  * (1 / (2 : ℝ) ^ (2 * s * (ell - ell / 10))) ^ 2)) := by
  classical
  have h : ∀ p ∈ (Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r), ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ τv p.1 ^ 2 * 2 ^ (p.2 * (2 * ell - ell / 10)) / 8 ∧
      99 * τv p.1 ^ 4 / 6400
        ≤ (m : ℝ) * ((2 : ℝ) ^ (p.2 * (ell / 10)) * (τv p.1 / (2 * 2 ^ (p.2 * ell))) ^ 2
            - ((m : ℝ) - 1) * (1 / (2 : ℝ) ^ (2 * p.2 * (ell / 10))
              * (1 / (2 : ℝ) ^ (2 * p.2 * (ell - ell / 10))) ^ 2)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.1 hp1
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hp2
    exact exists_petal_count_num_sharp ell p.2 (τv p.1) (hpos p.1 hi1 hir)
      (hbig p.1 hi1 hir p.2 hs1 hsr)
  choose! mf hmf0 hmfsharp hmf using h
  -- the crude bound follows from the sharp one, since `τ_i ≤ 1` and `s(2ℓ-b) ≤ 2rℓ`
  have hcrude : ∀ p ∈ (Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r), mf p ≤ 2 ^ (2 * r * ell) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.1 hp1
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hp2
    have h1 := hmfsharp p hp
    have hτ1 : τv p.1 ^ 2 ≤ 1 := by
      have h0 := hpos p.1 hi1 hir
      nlinarith [hle1 p.1 hi1 hir, h0]
    have hexp : (2 : ℝ) ^ (p.2 * (2 * ell - ell / 10)) ≤ 2 ^ (2 * r * ell) :=
      pow_le_pow_right₀ (by norm_num) (by
        have : ell / 10 ≤ ell := Nat.div_le_self ell 10
        calc p.2 * (2 * ell - ell / 10) ≤ p.2 * (2 * ell) := by
              exact Nat.mul_le_mul_left _ (by omega)
          _ ≤ r * (2 * ell) := Nat.mul_le_mul_right _ hsr
          _ = 2 * r * ell := by ring)
    have hpow : (0 : ℝ) < 2 ^ (2 * r * ell) := by positivity
    have : (mf p : ℝ) ≤ 2 ^ (2 * r * ell) := by
      refine le_trans h1 ?_
      nlinarith [hexp, hτ1, hpow, pow_pos (by norm_num : (0 : ℝ) < 2)
        (p.2 * (2 * ell - ell / 10)), sq_nonneg (τv p.1)]
    exact_mod_cast this
  refine ⟨(Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup mf + 1, by omega, ?_, ?_⟩
  · have hsuple : (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup mf ≤ 2 ^ (2 * r * ell) :=
      Finset.sup_le hcrude
    have hcast : (((Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup mf : ℕ) : ℝ)
        ≤ 2 ^ (2 * r * ell) := by exact_mod_cast hsuple
    push_cast
    linarith
  · intro i hi1 hir s hs1 hsr
    have hmem : (i, s) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 r :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi1, hir⟩, Finset.mem_Icc.2 ⟨hs1, hsr⟩⟩
    refine ⟨mf (i, s), ?_, ?_, ?_, ?_⟩
    · exact hmf0 (i, s) hmem
    · exact (Finset.le_sup (f := mf) hmem).trans (Nat.le_succ _)
    · exact hmfsharp (i, s) hmem
    · exact hmf (i, s) hmem

end Assembly

end UniqueGames.DKKMS
