import Grassmann.Subspace.LocalFun
import UniqueGames.KMS.Grassmann.Agreement
import UniqueGames.Walk.DotPairingNondegenerate

/-!
# KMS Lemma C.3 and Facts C.4–C.6

Lemma C.3 and Facts C.4–C.6 of Appendix C.3 ("Auxiliary lemmas and facts") of
Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*:

* `basis_exp` (Lemma C.3): a nontrivial character product has average at most `2^{-b+2}` in
  absolute value over uniformly random ordered bases of `F₂^b`;
* `fact_aux_1` (Fact C.4): `ell` uniformly random vectors of an `n`-dimensional `F₂`-space are
  linearly independent with probability at least `1 - 2^{ell-n}`;
* `fact_aux_2` (Fact C.5): their span meets a fixed `r`-dimensional subspace trivially with
  probability at least `1 - 2^{r+ell-n}`;
* `fact_aux_3` (Fact C.6): if `A ⊔ B = A' ⊔ B` and `(A ⊔ A') ⊓ B = ⊥`, then `A = A'`.

The paper assumes `1 ≤ ell ≤ n - 1` in Fact C.4 and `ell ≤ n - ell` in Fact C.5; the Lean
statements need neither.  Lemma C.3 is proved in `UniqueGames.KMS.Grassmann.Agreement`
(`abs_avg_independentBasis_characterProduct_le_of_exists_ne_zero`) and restated here with the dot
pairing.
-/

noncomputable section

namespace UniqueGames.KMS


open scoped BigOperators

/-! ## The character-product lemma over random bases -/

open Boolean
open Classical in
/-- **KMS Lemma C.3.**  If `s₁, …, s_b ∈ F₂^b` are not all
zero, then over a uniformly random linearly independent tuple `(v₁, …, v_b)` the average of
`∏ i, (-1)^⟨s_i, v_i⟩` is at most `4 / 2^b` in absolute value. -/
theorem basis_exp {b : ℕ} (s : Fin b → (Fin b → F2))
    (hs : ∃ i, s i ≠ 0) :
    |Probability.avg
      (fun v : {v : Fin b → (Fin b → F2) // LinearIndependent F2 v} =>
        ∏ i : Fin b, f2Sign (UniqueGames.dotPairing (s i) (v.1 i)))| ≤
      4 / (2 : ℝ) ^ b := by
  let sf : Fin b → ((Fin b → F2) →ₗ[F2] F2) :=
    fun i => UniqueGames.dotPairing (s i)
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    subst b
    exact Fin.elim0 (Classical.choose hs)
  have hsf : ∃ i, sf i ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    refine ⟨i, ?_⟩
    intro hzero
    apply hi
    apply dot_eq_zero_of_forall_left
    intro a
    have hsa : dot (ι := Fin b) (s i) a = 0 := by
      have h := LinearMap.congr_fun hzero a
      simpa [sf, UniqueGames.dotPairing_apply] using h
    simpa [dot_comm (ι := Fin b) (x := a) (y := s i)] using hsa
  simpa [sf] using
    (abs_avg_independentBasis_characterProduct_le_of_exists_ne_zero
      (t := b) hb sf hsf)

/-! ## Fact C.6: a complement criterion for equality -/

/-- **KMS Fact C.6.**  If `A ⊔ B = A' ⊔ B` and `(A ⊔ A') ⊓ B = ⊥`, then
`A = A'`. -/
theorem fact_aux_3 {V : Type*} [AddCommGroup V] [Module F2 V]
    {A A' B : Submodule F2 V}
    (hsup : A ⊔ B = A' ⊔ B)
    (hdisj : (A ⊔ A') ⊓ B = ⊥) :
    A = A' := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ A' ⊔ B := by
      rw [← hsup]
      exact (le_sup_left : A ≤ A ⊔ B) hx
    obtain ⟨x', hx'A, b, hb, hxb⟩ := Submodule.mem_sup.mp hx'
    have hb' : b ∈ (A ⊔ A') ⊓ B := by
      apply Submodule.mem_inf.mpr
      constructor
      · have hbexpr : b = x - x' := by
          rw [← hxb]
          abel
        rw [hbexpr]
        exact Submodule.sub_mem (A ⊔ A')
          ((le_sup_left : A ≤ A ⊔ A') hx) ((le_sup_right : A' ≤ A ⊔ A') hx'A)
      · exact hb
    have hb0 : b = 0 := (Submodule.mem_bot F2).mp (hdisj ▸ hb')
    rw [← hxb, hb0, add_zero]
    exact hx'A
  · intro x hx
    have hx' : x ∈ A ⊔ B := by
      rw [hsup]
      exact (le_sup_left : A' ≤ A' ⊔ B) hx
    obtain ⟨x', hx'A, b, hb, hxb⟩ := Submodule.mem_sup.mp hx'
    have hb' : b ∈ (A ⊔ A') ⊓ B := by
      apply Submodule.mem_inf.mpr
      constructor
      · have hbexpr : b = x - x' := by
          rw [← hxb]
          abel
        rw [hbexpr]
        exact Submodule.sub_mem (A ⊔ A')
          ((le_sup_right : A' ≤ A ⊔ A') hx) ((le_sup_left : A ≤ A ⊔ A') hx'A)
      · exact hb
    have hb0 : b = 0 := (Submodule.mem_bot F2).mp (hdisj ▸ hb')
    rw [← hxb, hb0, add_zero]
    exact hx'A

/-! ## Fact C.4: random tuples are independent -/

open Boolean Grassmann
open Classical in
/-- **KMS Fact C.4.**  In an `n`-dimensional `F₂`-space, `ell` independent
uniformly random vectors are linearly independent with probability at least
`1 - 2^ell / 2^n`. -/
theorem fact_aux_1
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    [Module.Finite F2 V] {n ell : ℕ}
    (hV : Module.finrank F2 V = n) :
    Probability.avg (fun x : Fin ell → V =>
      if LinearIndependent F2 x then (1 : ℝ) else 0) ≥
      1 - (2 : ℝ) ^ ell / 2 ^ n := by
  let dep : (Fin ell → V) → ℝ :=
    fun x => if ¬ LinearIndependent F2 x then (1 : ℝ) else 0
  have hdepavg : Probability.avg dep =
      dependentTupleDensity ell (Module.finrank F2 V) := by
    rw [show dep = (fun x : Fin ell → V =>
        if ¬ LinearIndependent F2 x then (1 : ℝ) else 0) by
      funext x
      rfl]
    rw [Probability.avg_dite_indicator]
    rw [← Fintype.card_subtype]
    change (Fintype.card {x : HVertex (Fin ell) V // ¬ IndepTuple x} : ℝ) /
      Fintype.card (HVertex (Fin ell) V) = _
    exact dependentTupleCard_div_eq ell
  have hdepbound :
      dependentTupleDensity ell (Module.finrank F2 V) ≤
        (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 V := by
    by_cases hle : ell ≤ Module.finrank F2 V
    · exact dependentTupleDensity_le hle
    · have hdep_le_one : Probability.avg dep ≤ 1 := by
        apply avg_le_one_of_le_one
        intro x
        simp only [dep]
        split <;> norm_num
      have hpow :
          (1 : ℝ) ≤ (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 V := by
        apply (le_div_iff₀ (by positivity :
          (0 : ℝ) < 2 ^ Module.finrank F2 V)).2
        have hm : Module.finrank F2 V ≤ ell :=
          Nat.le_of_lt (Nat.lt_of_not_ge hle)
        simpa using
          (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm)
      rw [← hdepavg]
      exact hdep_le_one.trans hpow
  have hbadbound : Probability.avg dep ≤ (2 : ℝ) ^ ell / 2 ^ n := by
    calc
      Probability.avg dep = dependentTupleDensity ell (Module.finrank F2 V) := hdepavg
      _ ≤ (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 V := hdepbound
      _ = (2 : ℝ) ^ ell / 2 ^ n := by rw [hV]
  have hgoodbad :
      Probability.avg (fun x : Fin ell → V =>
        if LinearIndependent F2 x then (1 : ℝ) else 0) =
        1 - Probability.avg dep := by
    calc
      Probability.avg (fun x : Fin ell → V =>
          if LinearIndependent F2 x then (1 : ℝ) else 0) =
          Probability.avg (fun x : Fin ell → V => 1 - dep x) := by
            apply Probability.avg_eq_of_const
            intro x
            by_cases hx : LinearIndependent F2 x <;>
              simp [dep, hx]
      _ = Probability.avg (fun _ : Fin ell → V => (1 : ℝ)) - Probability.avg dep := by
        rw [Probability.avg_sub]
      _ = 1 - Probability.avg dep := by
        rw [Probability.avg_const]
  calc
    1 - (2 : ℝ) ^ ell / 2 ^ n ≤ 1 - Probability.avg dep := by
      exact sub_le_sub_left hbadbound 1
    _ = Probability.avg (fun x : Fin ell → V =>
      if LinearIndependent F2 x then (1 : ℝ) else 0) := hgoodbad.symm

/-! ## Fact C.5: random tuples avoid a fixed subspace -/

/- The paper bounds the bad event by a union bound over the first `i` with
   `x_i ∈ H + span{x_1, …, x_{i-1}}`.  Here the bound is obtained in one step: a tuple whose span
   meets `H` nontrivially projects to a dependent tuple in `V ⧸ H`, and the density of dependent
   tuples (`dependentTupleDensity_le`) bounds those. -/

lemma span_intersection_ne_bot_implies_quotient_dependent
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {ell : ℕ} (H : Submodule F2 V) (x : Fin ell → V)
    (hbad : Submodule.span F2 (Set.range x) ⊓ H ≠ ⊥) :
    ¬ LinearIndependent F2 (fun i => H.mkQ (x i)) := by
  intro hli
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hbad
  have hyspan : y ∈ Submodule.span F2 (Set.range x) := hy.1
  have hyH : y ∈ H := hy.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hyspan
  have hyQ : H.mkQ y = 0 := by
    apply (LinearMap.mem_ker).mp
    rw [Submodule.ker_mkQ]
    exact hyH
  have hsum : ∑ i, c i • H.mkQ (x i) = 0 := by
    calc
      ∑ i, c i • H.mkQ (x i) = H.mkQ (∑ i, c i • x i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul]
      _ = H.mkQ y := by rw [hc]
      _ = 0 := hyQ
  have hc0 : ∀ i, c i = 0 :=
    (Fintype.linearIndependent_iff.mp hli) c hsum
  apply hy0
  rw [← hc]
  simp [hc0]

open Boolean Grassmann
open Classical in
/-- **KMS Fact C.5.**  In an `n`-dimensional `F₂`-space with an
`r`-dimensional subspace `H`, the span of `ell` independent uniformly random vectors meets `H`
only in `0` with probability at least `1 - 2^(r+ell) / 2^n`. -/
theorem fact_aux_2
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    [Module.Finite F2 V] {n r ell : ℕ} {H : Submodule F2 V}
    (hV : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H = r) :
    Probability.avg (fun x : Fin ell → V =>
      if Submodule.span F2 (Set.range x) ⊓ H = ⊥ then (1 : ℝ) else 0) ≥
      1 - (2 : ℝ) ^ (r + ell) / 2 ^ n := by
  let bad : (Fin ell → V) → ℝ :=
    fun x => if Submodule.span F2 (Set.range x) ⊓ H ≠ ⊥ then (1 : ℝ) else 0
  let dep : (Fin ell → (V ⧸ H)) → ℝ :=
    fun y => if ¬ LinearIndependent F2 y then (1 : ℝ) else 0
  let qmap : (Fin ell → V) →ₗ[F2] (Fin ell → (V ⧸ H)) :=
    { toFun := fun x i => H.mkQ (x i)
      map_add' := by
        intro x y
        funext i
        simp
      map_smul' := by
        intro c x
        funext i
        simp }
  have hqsurj : Function.Surjective qmap := by
    intro y
    choose x hx using fun i => Submodule.mkQ_surjective H (y i)
    refine ⟨x, ?_⟩
    funext i
    exact hx i
  have hpoint : ∀ x : Fin ell → V, bad x ≤ dep (qmap x) := by
    intro x
    by_cases hbad : Submodule.span F2 (Set.range x) ⊓ H ≠ ⊥
    · have hdep := span_intersection_ne_bot_implies_quotient_dependent H x hbad
      have hdep' : ¬ LinearIndependent F2 (qmap x) := by
        simpa [qmap] using hdep
      simp [bad, dep, hbad, hdep']
    · simp only [bad, dep, hbad, ↓reduceIte]
      split <;> norm_num
  have hbadavg : Probability.avg bad ≤ Probability.avg dep := by
    have havg := Probability.avg_le_avg (f := bad) (g := fun x => dep (qmap x)) (by
      intro x
      exact hpoint x)
    have hsurjavg := Grassmann.avg_comp_surjective_linearMap
      qmap hqsurj dep
    calc
      Probability.avg bad ≤ Probability.avg (fun x => dep (qmap x)) := havg
      _ = Probability.avg dep := by simpa using hsurjavg
  have hdepavg : Probability.avg dep =
      dependentTupleDensity ell (Module.finrank F2 (V ⧸ H)) := by
    rw [show dep = (fun y : Fin ell → (V ⧸ H) =>
        if ¬ LinearIndependent F2 y then (1 : ℝ) else 0) by
      funext y
      rfl]
    rw [Probability.avg_dite_indicator]
    rw [← Fintype.card_subtype]
    change (Fintype.card {y : HVertex (Fin ell) (V ⧸ H) // ¬ IndepTuple y} : ℝ) /
      Fintype.card (HVertex (Fin ell) (V ⧸ H)) = _
    exact dependentTupleCard_div_eq ell
  have hquotdim : Module.finrank F2 (V ⧸ H) = n - r := by
    rw [Submodule.finrank_quotient, hV, hH]
  have hrle : r ≤ n := by
    have hle := Submodule.finrank_le H
    omega
  have hdepbound :
      dependentTupleDensity ell (Module.finrank F2 (V ⧸ H)) ≤
        (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 (V ⧸ H) := by
    by_cases hle : ell ≤ Module.finrank F2 (V ⧸ H)
    · exact dependentTupleDensity_le hle
    · have hdep_le_one : Probability.avg dep ≤ 1 := by
        apply avg_le_one_of_le_one
        intro y
        simp only [dep]
        split <;> norm_num
      have hpow :
          (1 : ℝ) ≤ (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 (V ⧸ H) := by
        apply (le_div_iff₀ (by positivity :
          (0 : ℝ) < 2 ^ Module.finrank F2 (V ⧸ H))).2
        have hm : Module.finrank F2 (V ⧸ H) ≤ ell :=
          Nat.le_of_lt (Nat.lt_of_not_ge hle)
        simpa using
          (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm)
      rw [← hdepavg]
      exact hdep_le_one.trans hpow
  have hbadbound : Probability.avg bad ≤
      (2 : ℝ) ^ (r + ell) / 2 ^ n := by
    calc
      Probability.avg bad ≤ Probability.avg dep := hbadavg
      _ = dependentTupleDensity ell (Module.finrank F2 (V ⧸ H)) := hdepavg
      _ ≤ (2 : ℝ) ^ ell / 2 ^ Module.finrank F2 (V ⧸ H) := hdepbound
      _ = (2 : ℝ) ^ (r + ell) / 2 ^ n := by
        rw [hquotdim]
        rw [pow_sub₀ (2 : ℝ) (by norm_num) hrle]
        field_simp
        rw [pow_add]
        ring
  have hgoodbad :
      Probability.avg (fun x : Fin ell → V =>
        if Submodule.span F2 (Set.range x) ⊓ H = ⊥ then (1 : ℝ) else 0) =
        1 - Probability.avg bad := by
    calc
      Probability.avg (fun x : Fin ell → V =>
          if Submodule.span F2 (Set.range x) ⊓ H = ⊥ then (1 : ℝ) else 0) =
          Probability.avg (fun x : Fin ell → V => 1 - bad x) := by
            apply Probability.avg_eq_of_const
            intro x
            by_cases hx : Submodule.span F2 (Set.range x) ⊓ H = ⊥ <;>
              simp [bad, hx]
      _ = Probability.avg (fun _ : Fin ell → V => (1 : ℝ)) - Probability.avg bad := by
        rw [Probability.avg_sub]
      _ = 1 - Probability.avg bad := by
        rw [Probability.avg_const]
  calc
    1 - (2 : ℝ) ^ (r + ell) / 2 ^ n ≤ 1 - Probability.avg bad := by
      exact sub_le_sub_left hbadbound 1
    _ = Probability.avg (fun x : Fin ell → V =>
      if Submodule.span F2 (Set.range x) ⊓ H = ⊥ then (1 : ℝ) else 0) := hgoodbad.symm

end UniqueGames.KMS
