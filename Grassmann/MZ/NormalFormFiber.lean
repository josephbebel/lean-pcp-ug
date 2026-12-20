import ForMathlib.LinearAlgebra.SpanningTuples
import Grassmann.Graph.StarPseudorandom
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Grassmann.MZ.Definitions
import Grassmann.MZ.RestrictionReduction

/-!
# Lemma A.18 of Minzer–Zheng: counting fixed-prefix fibers

Counts used in Lemma A.18 of Minzer–Zheng, *Near optimal alphabet-soundness tradeoff PCPs*, once
Lemma A.17 has put a restriction in normal form. For `Q ≤ L ≤ Q ⊔ H` with `dim L = dim Q + b`, the
number of `b`-tuples in `H` that extend `Q` to `L` is the same for every such `L`
(`card_fixedPrefixFiber`). Consequently a uniformly random tail `t : Fin b → H` puts `[v | t]` in
`𝓛` with probability at most the Grassmann density of `𝓛` on the interval `[range v, range v ⊔ H]`
(`avg_fixedPrefix_colIndicator_le`).
-/

noncomputable section

namespace Grassmann.MZ



variable {K V W U : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]
  [AddCommGroup U] [Module K U] [Finite U]

/-- The number of ordered `b`-tuples spanning a `b`-dimensional subspace `M`: the number of
ordered bases of `M`. -/
theorem card_spanningTuples (M : Submodule K U) {b : ℕ}
    (hM : Module.finrank K M = b) :
    Nat.card {y : Fin b → U // Submodule.span K (Set.range y) = M} =
      ∏ k : Fin b, (Fintype.card K ^ b - Fintype.card K ^ k.1) := by
  exact (ForMathlib.natCard_spanningTuples M b).trans
    (congrArg (fun d => ∏ k : Fin d, (Fintype.card K ^ b - Fintype.card K ^ k.val)) hM)

/-- The number of `b`-tuples in `W` whose images under `g` span a `b`-dimensional `M ≤ range g`
is `|ker g|^b` times the number of ordered bases of `M`. -/
theorem card_normalFormFiber (g : W →ₗ[K] U) (M : Submodule K U) {b : ℕ}
    (hM : M ≤ LinearMap.range g) (hMb : Module.finrank K M = b) :
    Nat.card {t : Fin b → W //
        Submodule.span K (Set.range (fun j => g (t j))) = M} =
      Nat.card (LinearMap.ker g) ^ b *
        (∏ k : Fin b, (Fintype.card K ^ b - Fintype.card K ^ k.1)) := by
  rw [card_spanPreimage g M hM, card_spanningTuples M hMb]

/-- Fixed-prefix form of `card_normalFormFiber`: for `Q ≤ L ≤ Q ⊔ H` with
`dim L = dim Q + b`, the number of `b`-tuples in `H` that extend `Q` to `L` is
`|ker(H → V/Q)|^b` times the number of ordered bases of `K^b`. -/
theorem card_fixedPrefixFiber {Q L : Submodule K V} {H : Submodule K V} {b : ℕ}
    (hQL : Q ≤ L) (hLH : L ≤ Q ⊔ H)
    (hLdim : Module.finrank K L = Module.finrank K Q + b) :
    Nat.card {t : Fin b → H //
        Q ⊔ Submodule.span K (Set.range (fun j => (t j : V))) = L} =
      Nat.card (LinearMap.ker (Q.mkQ.comp H.subtype)) ^ b *
        (∏ k : Fin b, (Fintype.card K ^ b - Fintype.card K ^ k.1)) := by
  let g : H →ₗ[K] (V ⧸ Q) := Q.mkQ.comp H.subtype
  let M : Submodule K (V ⧸ Q) := L.map Q.mkQ
  letI : Finite (V ⧸ Q) := Finite.of_surjective Q.mkQ Q.mkQ_surjective
  have hM : M ≤ LinearMap.range g := by
    have hm := Submodule.map_mono (f := Q.mkQ) hLH
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq] at hm
    convert hm using 1 <;> simp [g, M, LinearMap.range_comp, Submodule.range_subtype]
  have hMb : Module.finrank K M = b := by
    letI : Module.Finite K V := Module.Finite.of_finite
    have hr := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.comp L.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      Submodule.ker_mkQ] at hr
    have hk := (Submodule.comapSubtypeEquivOfLe hQL).finrank_eq
    change Module.finrank K M + Module.finrank K (Q.comap L.subtype) =
      Module.finrank K L at hr
    omega
  have hiff (t : Fin b → H) :
      Q ⊔ Submodule.span K (Set.range (fun j => (t j : V))) = L ↔
        Submodule.span K (Set.range (fun j => g (t j))) = M := by
    have hs : Submodule.span K (Set.range (fun j => g (t j))) =
        (Submodule.span K (Set.range (fun j => (t j : V)))).map Q.mkQ := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hs]
    change Q ⊔ Submodule.span K (Set.range (fun j => (t j : V))) = L ↔
      Submodule.map Q.mkQ (Submodule.span K (Set.range (fun j => (t j : V)))) =
        L.map Q.mkQ
    constructor
    · intro h
      have hh := congrArg (Submodule.map Q.mkQ) h
      simpa only [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq] using hh
    · intro h
      have hh := congrArg (Submodule.comap Q.mkQ) h
      rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
        sup_eq_right.mpr hQL] at hh
      exact hh
  let e : {t : Fin b → H //
      Q ⊔ Submodule.span K (Set.range (fun j => (t j : V))) = L} ≃
      {t : Fin b → H //
        Submodule.span K (Set.range (fun j => g (t j))) = M} :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, card_normalFormFiber g M hM hMb]

open scoped Classical in
/-- The probability that a uniform `t : Fin b → H` spans, together with `Q`, a subspace of
dimension `dim Q + b` lying in `Lset` is at most the density of `Lset` on the interval
`[Q, Q ⊔ H]`. -/
theorem avg_fixedPrefix_span_le {n b : ℕ}
    (Q H : Submodule K (Fin n → K))
    [Fintype H]
    (Lset : Set (Submodule K (Fin n → K))) :
    EKL.avgOn (Finset.univ : Finset (Fin b → H)) (fun t : Fin b → H =>
      if Module.finrank K (↥(Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K))))) =
          Module.finrank K Q + b ∧
          (Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K)))) ∈ Lset
      then (1 : ℝ) else 0) ≤
      zoomMeasure (Module.finrank K Q + b) Q (Q ⊔ H) Lset := by
  let spanOf : (Fin b → H) → Submodule K (Fin n → K) := fun t =>
    Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K)))
  have hspan : ∀ t, Q ≤ spanOf t ∧ spanOf t ≤ Q ⊔ H := by
    intro t
    refine ⟨le_sup_left, sup_le le_sup_left ?_⟩
    refine Submodule.span_le.2 ?_
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.mem_sup_right (t j).property
  let I : Finset (Submodule K (Fin n → K)) :=
    grInterval (Module.finrank K Q + b) Q (Q ⊔ H)
  let c : ℕ := Nat.card (LinearMap.ker (Q.mkQ.comp H.subtype)) ^ b *
    ∏ k : Fin b, (Fintype.card K ^ b - Fintype.card K ^ k.1)
  have hfiber {L : Submodule K (Fin n → K)} (hL : L ∈ I) :
      (Finset.univ.filter (fun t : Fin b → H => spanOf t = L)).card = c := by
    have hL' := (Finset.mem_filter.mp hL).2
    have hc := card_fixedPrefixFiber (K := K) hL'.2.1 hL'.2.2 hL'.1
    simpa [spanOf, c, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc
  have hcard (A : Finset (Submodule K (Fin n → K))) (hA : A ⊆ I) :
      (Finset.univ.filter (fun t : Fin b → H => spanOf t ∈ A)).card = c * A.card := by
    have hmaps : ∀ t ∈ Finset.univ.filter (fun t : Fin b → H => spanOf t ∈ A),
        spanOf t ∈ A := by
      intro t ht
      exact (Finset.mem_filter.1 ht).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ = (∑ L ∈ A, c) := by
        apply Finset.sum_congr rfl
        intro L hL
        have heq :
            (Finset.univ.filter (fun t : Fin b → H => spanOf t ∈ A)).filter
                (fun t => spanOf t = L) =
              Finset.univ.filter (fun t : Fin b → H => spanOf t = L) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact h.2
          · intro h
            exact ⟨h ▸ hL, h⟩
        rw [heq, hfiber (hA hL)]
      _ = c * A.card := by simp [smul_eq_mul, Nat.mul_comm]
  let good : Finset (Submodule K (Fin n → K)) := I.filter (fun L => L ∈ Lset)
  have hnum : (∑ t : Fin b → H, (if Module.finrank K (spanOf t) =
      Module.finrank K Q + b ∧ spanOf t ∈ Lset then (1 : ℝ) else 0)) =
      (c * good.card : ℕ) := by
    have hind : ∀ t : Fin b → H,
        (Module.finrank K (spanOf t) = Module.finrank K Q + b ∧
          spanOf t ∈ Lset) ↔ spanOf t ∈ good := by
      intro t
      dsimp [good]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, hL⟩
        exact ⟨by simp [I, grInterval, hr, (hspan t).1, (hspan t).2], hL⟩
      · rintro ⟨hI, hL⟩
        have hr := (Finset.mem_filter.1 hI).2.1
        exact ⟨hr, hL⟩
    simp_rw [hind]
    have hbool := (Finset.card_filter (fun t : Fin b → H => spanOf t ∈ good)
      Finset.univ).symm
    calc
      _ = ((Finset.univ.filter (fun t : Fin b → H => spanOf t ∈ good)).card : ℝ) := by
        exact_mod_cast hbool
      _ = (c * good.card : ℕ) := by
        rw [hcard good (Finset.filter_subset _ _)]
  have hden : (c * I.card : ℝ) ≤ (Fintype.card (Fin b → H) : ℝ) := by
    have hle := Finset.card_le_univ
      (Finset.univ.filter (fun t : Fin b → H => spanOf t ∈ I))
    have hc := hcard I (by intro L hL; exact hL)
    rw [hc] at hle
    exact_mod_cast hle
  classical
  simp only [EKL.avgOn, zoomMeasure, Finset.card_univ]
  rw [hnum]
  have hmain : (c * good.card : ℝ) / (Fintype.card (Fin b → H) : ℝ) ≤
      (∑ L ∈ I, (if L ∈ Lset then (1 : ℝ) else 0)) / I.card := by
    by_cases hI : I.Nonempty
    · have hIpos : (0 : ℝ) < I.card := Nat.cast_pos.2 (Finset.card_pos.2 hI)
      by_cases hc : c = 0
      · simp [hc]
        positivity
      · have hcpos : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
        have hstep : (c * good.card : ℝ) / Fintype.card (Fin b → H) ≤
            (c * good.card : ℝ) / (c * I.card) := by
          apply div_le_div_of_nonneg_left
          · positivity
          · positivity
          · exact hden
        calc
          (c * good.card : ℝ) / Fintype.card (Fin b → H) ≤
              (c * good.card : ℝ) / (c * I.card) := hstep
          _ = (good.card : ℝ) / I.card := by field_simp
          _ = (∑ L ∈ I, (if L ∈ Lset then (1 : ℝ) else 0)) / I.card := by
            congr 1
            dsimp only [good]
            exact_mod_cast (Finset.card_filter (fun L => L ∈ Lset) I)
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      simp [good, hI0]
  simpa [I, Nat.cast_mul] using hmain

open scoped Classical in
/-- For `v` with linearly independent columns, the probability over a uniform tail
`t : Fin b → H` that `colIndicator (a + b) Lset [v | t] = 1` is at most the Grassmann density
of `Lset` on the interval `[range v, range v ⊔ H]`. -/
theorem avg_fixedPrefix_colIndicator_le {n a b : ℕ}
    (v : Matrix (Fin n) (Fin a) K) (hv : LinearIndependent K v.col)
    (H : Submodule K (Fin n → K)) [Fintype H]
    (Lset : Set (Submodule K (Fin n → K))) :
    EKL.avgOn (Finset.univ : Finset (Fin b → H))
      (fun t : Fin b → H =>
          colIndicator (a + b) Lset
            (fixedPrefixConcat v (fun x j => (t j : Fin n → K) x))) ≤
      zoomMeasure (a + b) (LinearMap.range v.mulVecLin)
        (LinearMap.range v.mulVecLin ⊔ H) Lset := by
  classical
  let tailMatrix : (Fin b → H) → Matrix (Fin n) (Fin b) K :=
    fun t x j => (t j : Fin n → K) x
  let Q : Submodule K (Fin n → K) := LinearMap.range v.mulVecLin
  have hvdim : Module.finrank K Q = a := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hv
    simp only [Fintype.card_fin] at h
    change a = Module.finrank K (Submodule.span K (Set.range v.col)) at h
    rw [← Matrix.range_mulVecLin] at h
    exact h.symm
  have hrange (t : Fin b → H) :
      LinearMap.range (fixedPrefixConcat v (tailMatrix t)).mulVecLin =
        Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K))) := by
    have hcols : Set.range (fixedPrefixConcat v (tailMatrix t)).col =
        Set.range v.col ∪ Set.range (fun j => (t j : Fin n → K)) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · left; refine ⟨k, ?_⟩; funext z
          exact (fixedPrefixConcat_left v (tailMatrix t) z k).symm
        · right; refine ⟨k, ?_⟩; funext z
          exact (fixedPrefixConcat_right v (tailMatrix t) z k).symm
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · refine ⟨Fin.castAdd b j, ?_⟩; funext z
          exact fixedPrefixConcat_left v (tailMatrix t) z j
        · refine ⟨Fin.natAdd a j, ?_⟩; funext z
          exact fixedPrefixConcat_right v (tailMatrix t) z j
    rw [Matrix.range_mulVecLin, hcols, Submodule.span_union]
    simp only [Q, Matrix.range_mulVecLin]
  have hpoint (t : Fin b → H) :
      colIndicator (a + b) Lset (fixedPrefixConcat v (tailMatrix t)) =
        (if Module.finrank K (↥(Q ⊔ Submodule.span K
          (Set.range (fun j => (t j : Fin n → K))))) = a + b ∧
            (Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K)))) ∈ Lset
          then (1 : ℝ) else 0) := by
    have hrank : Matrix.rank (fixedPrefixConcat v (tailMatrix t)) =
        Module.finrank K (↥(LinearMap.range
          (fixedPrefixConcat v (tailMatrix t)).mulVecLin)) := (Matrix.finrank_range_mulVecLin _).symm
    have hd : Matrix.rank (fixedPrefixConcat v (tailMatrix t)) =
        Module.finrank K (↥(Q ⊔ Submodule.span K
          (Set.range (fun j => (t j : Fin n → K))))) := by
      rw [hrank]
      exact congrArg (fun P : Submodule K (Fin n → K) => Module.finrank K P) (hrange t)
    simp only [colIndicator, hd, hrange t]
  change EKL.avgOn (Finset.univ : Finset (Fin b → H)) _ ≤ _
  have hfun : (fun t : Fin b → H =>
      colIndicator (a + b) Lset (fixedPrefixConcat v (tailMatrix t))) =
      (fun t : Fin b → H =>
        if Module.finrank K (↥(Q ⊔ Submodule.span K
            (Set.range (fun j => (t j : Fin n → K))))) = a + b ∧
            (Q ⊔ Submodule.span K (Set.range (fun j => (t j : Fin n → K)))) ∈ Lset
          then (1 : ℝ) else 0) := by
        funext t
        exact hpoint t
  rw [hfun]
  simpa [Q, hvdim] using avg_fixedPrefix_span_le Q H Lset

end Grassmann.MZ
