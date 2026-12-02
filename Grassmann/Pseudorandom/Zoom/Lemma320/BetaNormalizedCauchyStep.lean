import Grassmann.Pseudorandom.Zoom.Lemma320.PaperBound

/-!
# The beta-normalized Cauchy step of Lemma 3.20

Ingredients of the `s ≥ 1` part of Lemma 3.20 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), used after Lemma 3.8 has written a
zoom level as a lower term minus `β_{r-1,r-1}⁻¹` times a sum over avoiding maps. The file proves
the averaged Cauchy–Schwarz bound for such a combination when the number of summands is at most
`β_{r-1,r}`, the linearity of Fourier coefficients needed to apply it to restricted Fourier
coefficients, the behaviour of `H`-pseudorandomness and `{0,1}`-valuedness under the
one-coordinate zoom restriction, and the replacement of avoiding full-row-rank maps by their
semi-diagonal representatives (the Lemma 3.15 reduction) inside the averaged square mass.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
Averaged Cauchy–Schwarz for `x + β_{r-1,r-1}⁻¹ ∑_{i ∈ s} y_i`: if `|s| ≤ β_{r-1,r}`, the averaged
square mass is at most `1 + β_{r-1,r} / β_{r-1,r-1}²` times the sum of the averaged square masses
of `x` and of the `y_i`.
-/
theorem avg_sum_sq_add_beta_inv_finset_sum_le_one_add_beta_div_beta_sq_mul_of_card_le
    {α τ ι : Type*} [Fintype α] [Fintype τ] {r : ℕ}
    (s : Finset ι) (hcard : (s.card : ℝ) ≤ ((beta (r - 1) r : ℕ) : ℝ))
    (x : α → τ → ℝ) (y : ι → α → τ → ℝ) :
    Probability.avg (fun a : α =>
        ∑ t : τ,
          (x a t + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) *
            s.sum (fun i => y i a t)) ^ 2) ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2))) := by
  let c : ℝ := (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹)
  have hbase := avg_sum_sq_add_const_mul_finset_sum_le_one_add_card_mul_const_sq
    s c x y
  have hfactor_le :
      1 + (s.card : ℝ) * c ^ 2 ≤
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    have hmul :
        (s.card : ℝ) * c ^ 2 ≤ ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    have hfactor_eq :
        ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 =
          ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
      dsimp [c]
      rw [inv_pow]
      rw [div_eq_mul_inv]
    nlinarith
  have havg_sum_sq_nonneg (f : α → τ → ℝ) :
      0 ≤ Probability.avg (fun a : α => ∑ t : τ, (f a t) ^ 2) := by
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun t _ => sq_nonneg (f a t)))
    · exact Nat.cast_nonneg _
  have hinner_nonneg :
      0 ≤ Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
        s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
    apply add_nonneg
    · exact havg_sum_sq_nonneg x
    · exact Finset.sum_nonneg (fun i _ => havg_sum_sq_nonneg (y i))
  calc
    Probability.avg (fun a : α =>
        ∑ t : τ,
          (x a t + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) *
            s.sum (fun i => y i a t)) ^ 2)
        ≤ (1 + (s.card : ℝ) * c ^ 2) *
            (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
              s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2))) := by
          exact hbase
    _ ≤ (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2))) := by
          exact mul_le_mul_of_nonneg_right hfactor_le hinner_nonneg

/-- Fourier coefficients commute with multiplication by a real scalar. -/
theorem fourierCoeff_const_mul {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (c : ℝ) (F : HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => c * F x) T =
      c * fourierCoeff B F T := by
  unfold fourierCoeff
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  ring

/-- Fourier coefficients commute with a Finset-indexed sum of functions. -/
theorem fourierCoeff_finset_sum {σ : Type*} {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (s : Finset σ) (F : σ → HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => s.sum (fun i => F i x)) T =
      s.sum (fun i => fourierCoeff B (F i) T) := by
  classical
  let F' : s → HVertex ι V → ℝ := fun i x => F i.1 x
  have hsum_fun :
      (fun x : HVertex ι V => s.sum (fun i => F i x)) =
        fun x : HVertex ι V => ∑ i : s, F' i x := by
    funext x
    simpa [F'] using (Finset.sum_attach (s := s) (f := fun i => F i x)).symm
  calc
    fourierCoeff B (fun x : HVertex ι V => s.sum (fun i => F i x)) T
        = fourierCoeff B (fun x : HVertex ι V => ∑ i : s, F' i x) T := by
          rw [hsum_fun]
    _ = ∑ i : s, fourierCoeff B (F' i) T := by
          rw [fourierCoeff_sum]
    _ = s.sum (fun i => fourierCoeff B (F i) T) := by
          simpa [F'] using
            (Finset.sum_attach (s := s) (f := fun i => fourierCoeff B (F i) T))

/--
If `F = G - c ∑_{i ∈ s} H i` pointwise, then the averaged square mass of the restricted Fourier
coefficients of `F` is at most `1 + |s| c²` times the sum of the corresponding masses of `G` and
of the `H i` (Cauchy–Schwarz).

This is applied after TR18-006 Lemma 3.8 in the `s ≥ 1` part of Lemma 3.20.
-/
theorem avg_sum_prefixFourierCoefficientFunction_sub_const_mul_finset_sum_sq_le
    {σ κ : Type*} {t m : ℕ} {V : Type u}
    [Fintype κ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (s : Finset σ) (c : ℝ)
    (F G : HVertex (Fin (t + m)) V → ℝ)
    (H : σ → HVertex (Fin (t + m)) V → ℝ)
    (freq : κ → Fin m → V)
    (hpoint : ∀ z : HVertex (Fin (t + m)) V,
      F z = G z - c * s.sum (fun i => H i z)) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ k : κ, (prefixFourierCoefficientFunction B F (freq k) x) ^ 2) ≤
      (1 + (s.card : ℝ) * c ^ 2) *
        (Probability.avg (fun x : HVertex (Fin t) V =>
            ∑ k : κ, (prefixFourierCoefficientFunction B G (freq k) x) ^ 2) +
          s.sum (fun i =>
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ k : κ, (prefixFourierCoefficientFunction B (H i) (freq k) x) ^ 2))) := by
  classical
  let xcoeff : HVertex (Fin t) V → κ → ℝ := fun x k =>
    prefixFourierCoefficientFunction B G (freq k) x
  let ycoeff : σ → HVertex (Fin t) V → κ → ℝ := fun i x k =>
    prefixFourierCoefficientFunction B (H i) (freq k) x
  have hcoeff (x : HVertex (Fin t) V) (k : κ) :
      prefixFourierCoefficientFunction B F (freq k) x =
        xcoeff x k + (-c) * s.sum (fun i => ycoeff i x k) := by
    unfold prefixFourierCoefficientFunction
    let Ftail : HVertex (Fin m) V → ℝ := fun y => F (Fin.append x y)
    let Gtail : HVertex (Fin m) V → ℝ := fun y => G (Fin.append x y)
    let Htail : σ → HVertex (Fin m) V → ℝ := fun i y => H i (Fin.append x y)
    have htail :
        Ftail =
          fun y : HVertex (Fin m) V => Gtail y - c * s.sum (fun i => Htail i y) := by
      funext y
      dsimp [Ftail, Gtail, Htail]
      exact hpoint (Fin.append x y)
    calc
      fourierCoeff B Ftail (freq k)
          = fourierCoeff B
              (fun y : HVertex (Fin m) V =>
                Gtail y - c * s.sum (fun i => Htail i y)) (freq k) := by
            rw [htail]
      _ = fourierCoeff B Gtail (freq k) -
            fourierCoeff B
              (fun y : HVertex (Fin m) V => c * s.sum (fun i => Htail i y))
              (freq k) := by
            rw [fourierCoeff_sub]
      _ = fourierCoeff B Gtail (freq k) -
            c * s.sum (fun i => fourierCoeff B (Htail i) (freq k)) := by
            rw [fourierCoeff_const_mul]
            rw [fourierCoeff_finset_sum]
      _ = xcoeff x k + (-c) * s.sum (fun i => ycoeff i x k) := by
            dsimp [xcoeff, ycoeff, prefixFourierCoefficientFunction, Gtail, Htail]
            ring
  have hrewrite :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ k : κ, (prefixFourierCoefficientFunction B F (freq k) x) ^ 2) =
        Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ k : κ, (xcoeff x k + (-c) * s.sum (fun i => ycoeff i x k)) ^ 2) := by
    apply Probability.avg_eq_of_const
    intro x
    apply Finset.sum_congr rfl
    intro k _
    rw [hcoeff x k]
  have hcauchy :=
    avg_sum_sq_add_const_mul_finset_sum_le_one_add_card_mul_const_sq
      s (-c) xcoeff ycoeff
  rw [hrewrite]
  have hfactor : 1 + (s.card : ℝ) * (-c) ^ 2 = 1 + (s.card : ℝ) * c ^ 2 := by
    ring
  simpa [xcoeff, ycoeff, hfactor] using hcauchy

/--
The Cauchy step of `avg_sum_prefixFourierCoefficientFunction_sub_const_mul_finset_sum_sq_le`
with `c = β_{r-1,r-1}⁻¹`, as used in TR18-006 Lemma 3.20 after Lemma 3.8: if `|s| ≤ β_{r-1,r}`,
the factor is `1 + β_{r-1,r} / β_{r-1,r-1}²`.
-/
theorem avg_sum_prefixFourierCoefficientFunction_sub_beta_inv_finset_sum_sq_le
    {σ κ : Type*} {r t m : ℕ} {V : Type u}
    [Fintype κ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (s : Finset σ)
    (hcard : (s.card : ℝ) ≤ ((beta (r - 1) r : ℕ) : ℝ))
    (F G : HVertex (Fin (t + m)) V → ℝ)
    (H : σ → HVertex (Fin (t + m)) V → ℝ)
    (freq : κ → Fin m → V)
    (hpoint : ∀ z : HVertex (Fin (t + m)) V,
      F z = G z -
        (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * s.sum (fun i => H i z)) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ k : κ, (prefixFourierCoefficientFunction B F (freq k) x) ^ 2) ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun x : HVertex (Fin t) V =>
            ∑ k : κ, (prefixFourierCoefficientFunction B G (freq k) x) ^ 2) +
          s.sum (fun i =>
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ k : κ, (prefixFourierCoefficientFunction B (H i) (freq k) x) ^ 2))) := by
  let c : ℝ := (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹)
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_sub_const_mul_finset_sum_sq_le
      B s c F G H freq hpoint
  have hfactor_le :
      1 + (s.card : ℝ) * c ^ 2 ≤
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    have hmul :
        (s.card : ℝ) * c ^ 2 ≤ ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    have hfactor_eq :
        ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 =
          ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
      dsimp [c]
      rw [inv_pow]
      rw [div_eq_mul_inv]
    nlinarith
  have havg_sum_sq_nonneg (K : HVertex (Fin (t + m)) V → ℝ) :
      0 ≤ Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ k : κ, (prefixFourierCoefficientFunction B K (freq k) x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hinner_nonneg :
      0 ≤ Probability.avg (fun x : HVertex (Fin t) V =>
            ∑ k : κ, (prefixFourierCoefficientFunction B G (freq k) x) ^ 2) +
          s.sum (fun i =>
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ k : κ, (prefixFourierCoefficientFunction B (H i) (freq k) x) ^ 2)) := by
    apply add_nonneg
    · exact havg_sum_sq_nonneg G
    · exact Finset.sum_nonneg (fun i _ => havg_sum_sq_nonneg (H i))
  exact hbase.trans
    (mul_le_mul_of_nonneg_right hfactor_le hinner_nonneg)

/--
If `F` is `(r + 1, eps)`-`H`-pseudorandom, then its one-coordinate zoom restriction
`consZoomRestriction F a` is `(r, eps)`-`H`-pseudorandom. This is the conditioning step in the
recursive `s ≥ 1` part of TR18-006 Lemma 3.20.
-/
theorem _root_.Grassmann.HPseudorandom.consZoomRestriction_succ {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} {eps : ℝ}
    (hF : HPseudorandom F (r + 1) eps) (a : V) :
    HPseudorandom (consZoomRestriction F a) r eps := by
  unfold consZoomRestriction consTupleRestriction
  exact HPseudorandom.consTupleRestriction_succ
    (m := r + n) (r := r)
    (F := Grassmann.Pseudorandom.recastTupleFunction
      (by omega : r + n + 1 = (r + 1) + n) F)
    (HPseudorandom.recastTupleFunction
      (by omega : r + n + 1 = (r + 1) + n) hF) a

/--
The one-coordinate zoom restriction of a `{0,1}`-valued function is `{0,1}`-valued.
-/
theorem consZoomRestriction_eq_zero_or_one {r n : ℕ} {V : Type u}
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ}
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : V) :
    ∀ x : HVertex (Fin (r + n)) V, consZoomRestriction F a x = 0 ∨
      consZoomRestriction F a x = 1 := by
  intro x
  unfold consZoomRestriction consTupleRestriction recastTupleFunction
  exact h01 _

/-- A pseudorandom `{0,1}` table has a nonnegative pseudorandomness parameter. -/
theorem _root_.Grassmann.HPseudorandom.eps_nonneg_of_zero_or_one {ell r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} {eps : ℝ}
    (hpr : HPseudorandom F r eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    0 ≤ eps := by
  have havg_nonneg : 0 ≤ Probability.avg F := by
    apply Probability.avg_nonneg
    intro x
    rcases h01 x with hx | hx <;> simp [hx]
  exact havg_nonneg.trans hpr.avg_le_eps

/--
Semi-diagonal avoiding maps only translate the remaining fixed prefix, averaged
prefix, and Fourier-coefficient tail.  Therefore they preserve the averaged
square mass of fixed-prefix Fourier coefficients, after replacing the fixed
prefix by the translated one.
-/
theorem avg_sum_prefixFourierCoefficientFunction_semiDiagonal_cons_append_sq_eq
    {σ : Type*} [Fintype σ] {s t m : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (D : Submodule F2 (Fin ((s + (t + m)) + 1) → F2))
    (hdim : Module.finrank F2 D = s + (t + m))
    (hnot : firstBasisVector (s + (t + m)) ∉ D)
    (a0 : V) (a : HVertex (Fin s) V)
    (H : HVertex (Fin (s + (t + m))) V → ℝ) (freq : σ → Fin m → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ b : σ,
          (fourierCoeff B
            (fun y : HVertex (Fin m) V =>
              H (tupleLinearMapAction
                ((semiDiagonalFullRowRankMap D hdim hnot) :
                  (Fin (s + (t + m)) → F2) →ₗ[F2]
                    (Fin ((s + (t + m)) + 1) → F2))
                (Fin.cons a0 (Fin.append a (Fin.append x y)))))
            (freq b)) ^ 2) =
      Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ b : σ,
          (prefixFourierCoefficientFunction B
            (fun z : HVertex (Fin (t + m)) V =>
              H (Fin.append
                (fun i : Fin s =>
                  (semiDiagonalRow D hdim hnot (Fin.castAdd (t + m) i) 0) • a0 +
                    a i)
                z))
            (freq b) x) ^ 2) := by
  classical
  let fixedPrefix : HVertex (Fin s) V := fun i =>
    (semiDiagonalRow D hdim hnot (Fin.castAdd (t + m) i) 0) • a0 + a i
  let prefixShift : HVertex (Fin t) V := fun i =>
    (semiDiagonalRow D hdim hnot (Fin.natAdd s (Fin.castAdd m i)) 0) • a0
  let tailShift : HVertex (Fin m) V := fun i =>
    (semiDiagonalRow D hdim hnot (Fin.natAdd s (Fin.natAdd t i)) 0) • a0
  let restricted : HVertex (Fin (t + m)) V → ℝ := fun z =>
    H (Fin.append fixedPrefix z)
  have hpoint : ∀ (x : HVertex (Fin t) V) (y : HVertex (Fin m) V),
      tupleLinearMapAction
          ((semiDiagonalFullRowRankMap D hdim hnot) :
            (Fin (s + (t + m)) → F2) →ₗ[F2] (Fin ((s + (t + m)) + 1) → F2))
          (Fin.cons a0 (Fin.append a (Fin.append x y))) =
        Fin.append fixedPrefix (Fin.append
          (fun i : Fin t => prefixShift i + x i)
          (fun i : Fin m => tailShift i + y i)) := by
    intro x y
    ext k
    refine Fin.addCases (m := s) (n := t + m) (fun i => ?_) (fun j => ?_) k
    · rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
      simp [fixedPrefix]
    · refine Fin.addCases (m := t) (n := m) (fun i => ?_) (fun j => ?_) j
      · rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
        simp [prefixShift]
      · rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
        simp [tailShift]
  have hleft :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ b : σ,
            (fourierCoeff B
              (fun y : HVertex (Fin m) V =>
                H (tupleLinearMapAction
                  ((semiDiagonalFullRowRankMap D hdim hnot) :
                    (Fin (s + (t + m)) → F2) →ₗ[F2]
                      (Fin ((s + (t + m)) + 1) → F2))
                  (Fin.cons a0 (Fin.append a (Fin.append x y)))))
              (freq b)) ^ 2) =
        Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ b : σ,
            (fourierCoeff B
              (fun y : HVertex (Fin m) V =>
                restricted (Fin.append
                  (fun i : Fin t => prefixShift i + x i)
                  (fun i : Fin m => tailShift i + y i)))
              (freq b)) ^ 2) := by
    apply Probability.avg_eq_of_const
    intro x
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    unfold fourierCoeff
    apply Probability.avg_eq_of_const
    intro y
    change
      H (tupleLinearMapAction
          ((semiDiagonalFullRowRankMap D hdim hnot) :
            (Fin (s + (t + m)) → F2) →ₗ[F2] (Fin ((s + (t + m)) + 1) → F2))
          (Fin.cons a0 (Fin.append a (Fin.append x y)))) *
          hCharacter B (freq b) y =
        restricted (Fin.append
          (fun i : Fin t => prefixShift i + x i)
          (fun i : Fin m => tailShift i + y i)) *
          hCharacter B (freq b) y
    rw [hpoint x y]
  rw [hleft]
  exact avg_sum_prefixFourierCoefficientFunction_translate_sq_eq
    B restricted freq prefixShift tailShift

/--
Avoiding full-row-rank maps may be replaced by their semi-diagonal row-space
representatives inside the averaged square mass.  This is the Lean form of the
paper's Lemma 3.20 step saying that, after Lemma 3.15, the avoiding matrix may
be assumed semi-diagonal.
-/
theorem avg_sum_prefixFourierCoefficientFunction_avoiding_cons_append_sq_eq
    {σ : Type*} [Fintype σ] {s t m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (Amap : FullRowRankMap (Fin (s + (t + m))) (Fin ((s + (t + m)) + 1)))
    (hA : firstBasisVector (s + (t + m)) ∉ Amap.rowSpace)
    (a0 : V) (a : HVertex (Fin s) V)
    (H : HVertex (Fin (s + (t + m))) V → ℝ) (hH : BasisInvariant H)
    (freq : σ → Fin m → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ b : σ,
          (fourierCoeff B
            (fun y : HVertex (Fin m) V =>
              H (tupleLinearMapAction
                (Amap : (Fin (s + (t + m)) → F2) →ₗ[F2]
                  (Fin ((s + (t + m)) + 1) → F2))
                (Fin.cons a0 (Fin.append a (Fin.append x y)))))
            (freq b)) ^ 2) =
      Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ b : σ,
          (prefixFourierCoefficientFunction B
            (fun z : HVertex (Fin (t + m)) V =>
              H (Fin.append
                (fun i : Fin s =>
                  (semiDiagonalRow Amap.rowSpace
                      (by simpa using FullRowRankMap.finrank_rowSpace Amap) hA
                      (Fin.castAdd (t + m) i) 0) • a0 + a i)
                z))
            (freq b) x) ^ 2) := by
  classical
  let D : Submodule F2 (Fin ((s + (t + m)) + 1) → F2) := Amap.rowSpace
  let hdim : Module.finrank F2 D = s + (t + m) := by
    dsimp [D]
    simpa using FullRowRankMap.finrank_rowSpace Amap
  let S : FullRowRankMap (Fin (s + (t + m))) (Fin ((s + (t + m)) + 1)) :=
    semiDiagonalFullRowRankMap D hdim hA
  have hreplace :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ b : σ,
            (fourierCoeff B
              (fun y : HVertex (Fin m) V =>
                H (tupleLinearMapAction
                  (Amap : (Fin (s + (t + m)) → F2) →ₗ[F2]
                    (Fin ((s + (t + m)) + 1) → F2))
                  (Fin.cons a0 (Fin.append a (Fin.append x y)))))
              (freq b)) ^ 2) =
        Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ b : σ,
            (fourierCoeff B
              (fun y : HVertex (Fin m) V =>
                H (tupleLinearMapAction
                  (S : (Fin (s + (t + m)) → F2) →ₗ[F2]
                    (Fin ((s + (t + m)) + 1) → F2))
                  (Fin.cons a0 (Fin.append a (Fin.append x y)))))
              (freq b)) ^ 2) := by
    apply Probability.avg_eq_of_const
    intro x
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    unfold fourierCoeff
    apply Probability.avg_eq_of_const
    intro y
    change
      H (tupleLinearMapAction
          (Amap : (Fin (s + (t + m)) → F2) →ₗ[F2]
            (Fin ((s + (t + m)) + 1) → F2))
          (Fin.cons a0 (Fin.append a (Fin.append x y)))) *
          hCharacter B (freq b) y =
        H (tupleLinearMapAction
          (S : (Fin (s + (t + m)) → F2) →ₗ[F2]
            (Fin ((s + (t + m)) + 1) → F2))
          (Fin.cons a0 (Fin.append a (Fin.append x y)))) *
          hCharacter B (freq b) y
    have hbasis :=
      basisInvariant_tupleLinearMapAction_semiDiagonalReplacement hH Amap hA
        (Fin.cons a0 (Fin.append a (Fin.append x y)))
    rw [hbasis]
  rw [hreplace]
  exact avg_sum_prefixFourierCoefficientFunction_semiDiagonal_cons_append_sq_eq
    B D hdim hA a0 a H freq

end Grassmann.Pseudorandom
