import UniqueGames.DKKMS.AgreementTest.SmallIntersection
import UniqueGames.DKKMS.ListDecoding.FlagSampling

/-!
# Exact fixed-dimension flag averaging

The Barak–Kothari–Steurer (BKS) argument produces a Grassmann interval `A ≤ L ≤ B` whose lower
dimension plus upper codimension is at most `R`.  The main hypothesis of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS) asks for a zoom-in of dimension exactly `R` and a zoom-out
of codimension exactly `R`.  This file passes from one to the other by a flag double count:
average first over upper refinements `W` of exact dimension, then over lower refinements `Q` of
exact dimension, and finally over `L ∈ [Q, W]`.  Every original `L ∈ [A, B]` lies in the same
number of such flags, so the total average equals the interval average (`avgOn_exactFlags_eq`)
and some flag does at least as well (`exists_fixedFlag_avgOn_ge_of_complexity_le`).
-/

noncomputable section

namespace UniqueGames.BKS

open DKKMS
open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]
  [Module.Finite F2 V]

/-! ## The two incidence identities -/

/-- Summing first over `q`-spaces above `A` and then over `ell`-spaces
above them counts each `ell`-space by the constant number of `q`-spaces
between `A` and it. -/
theorem sum_zoom_flag_between
    {A W : Submodule F2 V} {q ell : ℕ}
    (hAq : Module.finrank F2 A ≤ q) (f : GrVertex ell V → ℝ) :
    ∑ Q ∈ zoom q A W, ∑ L ∈ zoom ell (Q : Submodule F2 V) W, f L =
      grCard (ell - Module.finrank F2 A) (q - Module.finrank F2 A) *
        ∑ L ∈ zoom ell A W, f L := by
  classical
  have hswap : ∀ (Q : GrVertex q V) (L : GrVertex ell V),
      (Q ∈ zoom q A W ∧ L ∈ zoom ell (Q : Submodule F2 V) W) ↔
        (Q ∈ zoom q A (L : Submodule F2 V) ∧ L ∈ zoom ell A W) := by
    intro Q L
    simp only [mem_zoom]
    constructor
    · rintro ⟨⟨hAQ, _hQW⟩, hQL, hLW⟩
      exact ⟨⟨hAQ, hQL⟩, hAQ.trans hQL, hLW⟩
    · rintro ⟨⟨hAQ, hQL⟩, _hAL, hLW⟩
      exact ⟨⟨hAQ, hQL.trans hLW⟩, hQL, hLW⟩
  rw [Finset.sum_comm' hswap]
  have hrow : ∀ L ∈ zoom ell A W,
      ∑ _Q ∈ zoom q A (L : Submodule F2 V), f L =
        grCard (ell - Module.finrank F2 A)
          (q - Module.finrank F2 A) * f L := by
    intro L _
    rw [Finset.sum_const, nsmul_eq_mul,
      card_zoom_eq_grCard (mem_zoom.1 ‹L ∈ zoom ell A W›).1 rfl hAq, L.2]
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]

/-- Summing first over `w`-spaces between `A` and `B` and then over
`ell`-spaces below them counts each `ell`-space by the constant number of
`w`-spaces between it and `B`. -/
theorem sum_zoom_coflag_between
    {A B : Submodule F2 V} {ell w : ℕ}
    (hellw : ell ≤ w) (f : GrVertex ell V → ℝ) :
    ∑ W ∈ zoom w A B, ∑ L ∈ zoom ell A (W : Submodule F2 V), f L =
      grCard (Module.finrank F2 B - ell) (w - ell) *
        ∑ L ∈ zoom ell A B, f L := by
  classical
  have hswap : ∀ (W : GrVertex w V) (L : GrVertex ell V),
      (W ∈ zoom w A B ∧ L ∈ zoom ell A (W : Submodule F2 V)) ↔
        (W ∈ zoom w (L : Submodule F2 V) B ∧ L ∈ zoom ell A B) := by
    intro W L
    simp only [mem_zoom]
    constructor
    · rintro ⟨⟨_hAW, hWB⟩, hAL, hLW⟩
      exact ⟨⟨hLW, hWB⟩, hAL, hLW.trans hWB⟩
    · rintro ⟨⟨hLW, hWB⟩, hAL, _hLB⟩
      exact ⟨⟨hAL.trans hLW, hWB⟩, hAL, hLW⟩
  rw [Finset.sum_comm' hswap]
  have hrow : ∀ L ∈ zoom ell A B,
      ∑ _W ∈ zoom w (L : Submodule F2 V) B, f L =
        grCard (Module.finrank F2 B - ell) (w - ell) * f L := by
    intro L hL
    rw [Finset.sum_const, nsmul_eq_mul,
      card_zoom_eq_grCard (mem_zoom.1 hL).2 L.2 hellw]
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]

/-! ## Normalized averaging forms -/

/-- Uniformly sample `Q ∈ [A,W]` of dimension `q`, then uniformly sample
`L ∈ [Q,W]` of dimension `ell`.  The marginal distribution of `L` is
uniform on `[A,W]`. -/
theorem avgOn_zoom_flag_between
    {A W : Submodule F2 V} {q ell : ℕ}
    (hAW : A ≤ W) (hAq : Module.finrank F2 A ≤ q)
    (hqell : q ≤ ell) (hellW : ell ≤ Module.finrank F2 W)
    (f : GrVertex ell V → ℝ) :
    Probability.avgOn (zoom q A W)
        (fun Q => Probability.avgOn (zoom ell (Q : Submodule F2 V) W) f) =
      Probability.avgOn (zoom ell A W) f := by
  classical
  set NQ := (zoom q A W).card with hNQ
  set NL := (zoom ell A W).card with hNL
  set NI := grCard (Module.finrank F2 W - q) (ell - q) with hNI
  set NF := grCard (ell - Module.finrank F2 A)
    (q - Module.finrank F2 A) with hNF
  have hinner : ∀ Q ∈ zoom q A W,
      (zoom ell (Q : Submodule F2 V) W).card = NI := by
    intro Q hQ
    rw [hNI, card_zoom_eq_grCard (mem_zoom.1 hQ).2 Q.2 hqell]
  have hNQpos : 0 < NQ := Finset.card_pos.2
    (zoom_nonempty hAW hAq (hqell.trans hellW))
  have hNLpos : 0 < NL := Finset.card_pos.2
    (zoom_nonempty hAW (hAq.trans hqell) hellW)
  obtain ⟨Q₀, hQ₀⟩ : (zoom q A W).Nonempty :=
    Finset.card_pos.1 hNQpos
  have hNIpos : 0 < NI := by
    rw [← hinner Q₀ hQ₀]
    exact Finset.card_pos.2
      (zoom_nonempty (mem_zoom.1 hQ₀).2 (by rw [Q₀.2]; exact hqell) hellW)
  have hnorm : (NQ : ℝ) * NI = NF * NL := by
    have h := sum_zoom_flag_between (A := A) (W := W) hAq
      (fun _ : GrVertex ell V => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [hinner Q hQ]),
      Finset.sum_const, nsmul_eq_mul] at h
    simpa [hNQ, hNL, hNF] using h
  have hstep : ∀ Q ∈ zoom q A W,
      Probability.avgOn (zoom ell (Q : Submodule F2 V) W) f =
        (∑ L ∈ zoom ell (Q : Submodule F2 V) W, f L) / NI := by
    intro Q hQ
    have hc := hinner Q hQ
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hc]; omega), hc]
  rw [avgOn_congr _ hstep]
  unfold Probability.avgOn
  rw [dite_eq_right (by omega : NQ ≠ 0),
    dite_eq_right (by omega : NL ≠ 0),
    ← Finset.sum_div, sum_zoom_flag_between hAq, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination
    (-(∑ L ∈ zoom ell A W, f L)) * hnorm

/-- Uniformly sample an exact-dimensional upper coflag `W ∈ [A,B]`, then
uniformly sample `L ∈ [A,W]`.  The marginal distribution of `L` is uniform
on `[A,B]`. -/
theorem avgOn_zoom_coflag_between
    {A B : Submodule F2 V} {ell w : ℕ}
    (hAB : A ≤ B) (haell : Module.finrank F2 A ≤ ell)
    (hellw : ell ≤ w) (hwB : w ≤ Module.finrank F2 B)
    (f : GrVertex ell V → ℝ) :
    Probability.avgOn (zoom w A B)
        (fun W => Probability.avgOn (zoom ell A (W : Submodule F2 V)) f) =
      Probability.avgOn (zoom ell A B) f := by
  classical
  set NW := (zoom w A B).card with hNW
  set NL := (zoom ell A B).card with hNL
  set NI := grCard (w - Module.finrank F2 A)
    (ell - Module.finrank F2 A) with hNI
  set NF := grCard (Module.finrank F2 B - ell) (w - ell) with hNF
  have hinner : ∀ W ∈ zoom w A B,
      (zoom ell A (W : Submodule F2 V)).card = NI := by
    intro W hW
    rw [hNI, card_zoom_eq_grCard (mem_zoom.1 hW).1 rfl haell, W.2]
  have hNWpos : 0 < NW := Finset.card_pos.2
    (zoom_nonempty hAB (haell.trans hellw) hwB)
  have hNLpos : 0 < NL := Finset.card_pos.2
    (zoom_nonempty hAB haell (hellw.trans hwB))
  obtain ⟨W₀, hW₀⟩ : (zoom w A B).Nonempty :=
    Finset.card_pos.1 hNWpos
  have hNIpos : 0 < NI := by
    rw [← hinner W₀ hW₀]
    exact Finset.card_pos.2
      (zoom_nonempty (mem_zoom.1 hW₀).1 haell (by rw [W₀.2]; exact hellw))
  have hnorm : (NW : ℝ) * NI = NF * NL := by
    have h := sum_zoom_coflag_between (A := A) (B := B) hellw
      (fun _ : GrVertex ell V => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl (fun W hW => by rw [hinner W hW]),
      Finset.sum_const, nsmul_eq_mul] at h
    simpa [hNW, hNL, hNF] using h
  have hstep : ∀ W ∈ zoom w A B,
      Probability.avgOn (zoom ell A (W : Submodule F2 V)) f =
        (∑ L ∈ zoom ell A (W : Submodule F2 V), f L) / NI := by
    intro W hW
    have hc := hinner W hW
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hc]; omega), hc]
  rw [avgOn_congr _ hstep]
  unfold Probability.avgOn
  rw [dite_eq_right (by omega : NW ≠ 0),
    dite_eq_right (by omega : NL ≠ 0),
    ← Finset.sum_div, sum_zoom_coflag_between hellw, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination
    (-(∑ L ∈ zoom ell A B, f L)) * hnorm

/-! ## Exact flags and selection -/

/-- The complete exact-flag average is exactly the original interval average. -/
theorem avgOn_exactFlags_eq
    {A B : Submodule F2 V} {q ell w : ℕ}
    (hAB : A ≤ B) (hAq : Module.finrank F2 A ≤ q)
    (hqell : q ≤ ell) (hellw : ell ≤ w)
    (hwB : w ≤ Module.finrank F2 B)
    (f : GrVertex ell V → ℝ) :
    Probability.avgOn (zoom w A B) (fun W =>
        Probability.avgOn (zoom q A (W : Submodule F2 V)) (fun Q =>
          Probability.avgOn (zoom ell (Q : Submodule F2 V)
            (W : Submodule F2 V)) f)) =
      Probability.avgOn (zoom ell A B) f := by
  calc
    Probability.avgOn (zoom w A B) (fun W =>
        Probability.avgOn (zoom q A (W : Submodule F2 V)) (fun Q =>
          Probability.avgOn (zoom ell (Q : Submodule F2 V)
            (W : Submodule F2 V)) f)) =
      Probability.avgOn (zoom w A B) (fun W =>
        Probability.avgOn (zoom ell A (W : Submodule F2 V)) f) := by
          apply avgOn_congr
          intro W hW
          exact avgOn_zoom_flag_between
            (mem_zoom.1 hW).1 hAq hqell (by rw [W.2]; exact hellw) f
    _ = Probability.avgOn (zoom ell A B) f :=
      avgOn_zoom_coflag_between hAB (hAq.trans hqell) hellw hwB f

/-- Some exact flag has inner average at least the original interval average. -/
theorem exists_exactFlag_avgOn_ge
    {A B : Submodule F2 V} {q ell w : ℕ}
    (hAB : A ≤ B) (hAq : Module.finrank F2 A ≤ q)
    (hqell : q ≤ ell) (hellw : ell ≤ w)
    (hwB : w ≤ Module.finrank F2 B)
    (f : GrVertex ell V → ℝ) :
    ∃ Q W : Submodule F2 V,
      A ≤ Q ∧ Q ≤ W ∧ W ≤ B ∧
        Module.finrank F2 Q = q ∧ Module.finrank F2 W = w ∧
          Probability.avgOn (zoom ell A B) f ≤ Probability.avgOn (zoom ell Q W) f := by
  have hWne : (zoom w A B).Nonempty :=
    zoom_nonempty hAB (hAq.trans hqell |>.trans hellw) hwB
  obtain ⟨W, hW, hWavg⟩ := exists_mem_avgOn_le hWne
    (fun W => Probability.avgOn (zoom q A (W : Submodule F2 V)) (fun Q =>
      Probability.avgOn (zoom ell (Q : Submodule F2 V) (W : Submodule F2 V)) f))
  have hQne : (zoom q A (W : Submodule F2 V)).Nonempty :=
    zoom_nonempty (mem_zoom.1 hW).1 hAq
      (by rw [W.2]; exact hqell.trans hellw)
  obtain ⟨Q, hQ, hQavg⟩ := exists_mem_avgOn_le hQne
    (fun Q => Probability.avgOn
      (zoom ell (Q : Submodule F2 V) (W : Submodule F2 V)) f)
  refine ⟨Q, W, (mem_zoom.1 hQ).1, (mem_zoom.1 hQ).2,
    (mem_zoom.1 hW).2, Q.2, W.2, ?_⟩
  rw [← avgOn_exactFlags_eq hAB hAq hqell hellw hwB f]
  exact hWavg.trans hQavg

/-- **Fixed `(R, R)` flag regularization.**  Let `dim V = n`, `A ≤ B` with
`dim A + codim B ≤ R`, `R ≤ ell` and `R + ell ≤ n`.  Then there are `Q ≤ W` with `dim Q = R` and
`dim W = n - R` such that the average of `f` over `ell`-spaces in `[Q, W]` is at least its average
over `ell`-spaces in `[A, B]`. -/
theorem exists_fixedFlag_avgOn_ge_of_complexity_le
    {A B : Submodule F2 V} {n R ell : ℕ}
    (hV : Module.finrank F2 V = n) (hAB : A ≤ B)
    (hcomplex :
      Module.finrank F2 A + submoduleCodim B ≤ R)
    (hRell : R ≤ ell) (hRtail : R + ell ≤ n)
    (f : GrVertex ell V → ℝ) :
    ∃ Q W : Submodule F2 V,
      Q ≤ W ∧ Module.finrank F2 Q = R ∧
        Module.finrank F2 W = n - R ∧
          Probability.avgOn (zoom ell A B) f ≤ Probability.avgOn (zoom ell Q W) f := by
  have hA : Module.finrank F2 A ≤ R := by omega
  have hBcodim : submoduleCodim B ≤ R := by omega
  have hellW : ell ≤ n - R := by omega
  have hWB : n - R ≤ Module.finrank F2 B := by
    unfold submoduleCodim at hBcodim
    have hBle := Submodule.finrank_le B
    rw [hV] at hBle hBcodim
    omega
  obtain ⟨Q, W, _hAQ, hQW, _hWB, hQ, hW, havg⟩ :=
    exists_exactFlag_avgOn_ge hAB hA hRell hellW hWB f
  exact ⟨Q, W, hQW, hQ, hW, havg⟩

end UniqueGames.BKS
