import Grassmann.EKL.F2.SubspaceCounting
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Bounds on the Möbius function of the subspace lattice

This file bounds the Möbius function `μ` of the lattice of subspaces of a finite vector space:
`|μ(⊥, P)| ≤ q^{2 (dim P)²}` (`mu_bot_natAbs_bound`) and `|μ(P, ⊤)| ≤ q^{2 (codim P)²}`
(`mu_top_natAbs_bound`).  These give the coefficient bound `|a_{i,j}| ≤ q^{2i² + 2j²}` in
Lemma 5.4 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of
linear maps*. As in the paper, the proof is by strong induction on the dimension, using the defining
recurrence of `μ` grouped by the dimension of the intermediate subspace.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Finite E]

lemma nat_le_pow_of_two_le {q k : ℕ} (hq : 2 ≤ q) : k ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero =>
          simp only [Nat.pow_succ, Nat.pow_zero]
          omega
      | succ k =>
          rw [Nat.pow_succ]
          calc
            k.succ.succ ≤ 2 * k.succ := by omega
            _ ≤ 2 * q ^ k.succ := Nat.mul_le_mul_left 2 ih
            _ ≤ q ^ k.succ * q := by
              rw [Nat.mul_comm 2]
              exact Nat.mul_le_mul_left _ hq

lemma mu_exponent_bound {k i : ℕ} (hi : i < k) :
    2 * i^2 + k * (k-i) ≤ 2*k^2-k := by
  apply (Nat.le_sub_iff_add_le (by nlinarith [Nat.zero_le (k*k)])).2
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  have hbase : 2 * i^2 + (i + 1 + t) * ((i + 1 + t)-i) + (i+1+t) ≤
      2*(i+1+t)^2 := by
    have he : i+1+t-i=1+t := by omega
    rw [he]
    nlinarith [Nat.zero_le (i*t), Nat.zero_le (t*t), Nat.zero_le (i*i)]
  simpa [ht] using hbase

lemma mu_rank_fiber_card_le (P : Submodule K E) (k i : ℕ)
    (hPk : Module.finrank K P = k) (hi : i < k) :
    (Finset.filter (fun Q : Submodule K E => Module.finrank K Q = i)
      (Finset.Ico (⊥ : Submodule K E) P)).card ≤
      Nat.card K ^ (k * (k - i)) := by
  letI : Fintype P := Fintype.ofFinite _
  letI : Finite (Submodule K P) :=
    Finite.of_injective (fun R : Submodule K P => (R : Set P)) SetLike.coe_injective
  letI : Fintype (Submodule K P) := Fintype.ofFinite _
  let fiber := Finset.filter (fun Q : Submodule K E => Module.finrank K Q = i)
      (Finset.Ico (⊥ : Submodule K E) P)
  let target : Finset {R : Submodule K P // Module.finrank K R = i} := Finset.univ
  let mapFiber : (↥fiber) → {R : Submodule K P // Module.finrank K R = i} :=
    fun Q => ⟨Q.1.comap P.subtype, by
      have hQ := Q.2
      simp only [fiber, Finset.mem_filter, Finset.mem_Ico] at hQ
      have hle : Q.1 ≤ P := hQ.1.2.le
      have hdim := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
      rw [hdim]
      exact hQ.2⟩
  have hmap : Set.MapsTo mapFiber (↑fiber.attach) (↑target) := by
    intro Q hQ
    simp [target]
  have hinj : Set.InjOn mapFiber (↑fiber.attach) := by
    intro Q hQ R hR hQR
    have hQ' := Q.2
    have hR' := R.2
    simp only [fiber, Finset.mem_filter, Finset.mem_Ico] at hQ' hR'
    have hQle : Q.1 ≤ P := hQ'.1.2.le
    have hRle : R.1 ≤ P := hR'.1.2.le
    have hm : Q.1.comap P.subtype = R.1.comap P.subtype :=
      congrArg Subtype.val hQR
    have hQmap : Submodule.map P.subtype (Q.1.comap P.subtype) = Q.1 := by
      rw [Submodule.map_comap_eq_of_le]
      simpa [Submodule.range_subtype] using hQle
    have hRmap : Submodule.map P.subtype (R.1.comap P.subtype) = R.1 := by
      rw [Submodule.map_comap_eq_of_le]
      simpa [Submodule.range_subtype] using hRle
    apply Subtype.ext
    calc
      Q.1 = Submodule.map P.subtype (Q.1.comap P.subtype) := hQmap.symm
      _ = Submodule.map P.subtype (R.1.comap P.subtype) :=
        congrArg (Submodule.map P.subtype) hm
      _ = R.1 := hRmap
  have hcard := Finset.card_le_card_of_injOn mapFiber hmap hinj
  rw [Finset.card_attach] at hcard
  change fiber.card ≤ _ at hcard
  calc
    fiber.card ≤ Fintype.card {R : Submodule K P // Module.finrank K R = i} := by
      simpa [target] using hcard
    _ = Nat.card {R : Submodule K P // Module.finrank K R = i} := by
      symm
      exact Nat.card_eq_fintype_card
    _ ≤ Nat.card K ^ (Module.finrank K P * (Module.finrank K P - i)) :=
      submodule_finrank_card_le_complement (K := K) (E := P) i (by omega)
    _ = Nat.card K ^ (k * (k-i)) := by rw [hPk]

lemma mu_top_rank_fiber_card_le (P : Submodule K E) (k i : ℕ)
    (hPk : Module.finrank K (E ⧸ P) = k) (hi : i < k) :
    (Finset.filter (fun Q : Submodule K E =>
        Module.finrank K (E ⧸ Q) = i)
      (Finset.Ioc P (⊤ : Submodule K E))).card ≤
      Nat.card K ^ (k * (k - i)) := by
  letI : Finite (E ⧸ P) := Finite.of_surjective P.mkQ P.mkQ_surjective
  letI : Fintype (E ⧸ P) := Fintype.ofFinite _
  letI : Finite (Submodule K (E ⧸ P)) :=
    Finite.of_injective (fun R : Submodule K (E ⧸ P) => (R : Set (E ⧸ P)))
      SetLike.coe_injective
  letI : Fintype (Submodule K (E ⧸ P)) := Fintype.ofFinite _
  let fiber := Finset.filter (fun Q : Submodule K E =>
      Module.finrank K (E ⧸ Q) = i) (Finset.Ioc P (⊤ : Submodule K E))
  let target : Finset {R : Submodule K (E ⧸ P) // Module.finrank K R = k-i} := Finset.univ
  let mapFiber : (↥fiber) → {R : Submodule K (E ⧸ P) // Module.finrank K R = k-i} :=
    fun Q => ⟨Submodule.map P.mkQ Q.1, by
      have hQ := Q.2
      change Q.1 ∈ fiber at hQ
      have hQmem := (Finset.mem_filter.mp hQ).1
      have hPQ : P ≤ Q.1 := (Finset.mem_Ioc.mp hQmem).1.le
      have hmapdim := LinearMap.finrank_range_add_finrank_ker
        (P.mkQ.domRestrict Q.1)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hmapdim
      rw [Submodule.ker_mkQ] at hmapdim
      rw [(Submodule.comapSubtypeEquivOfLe hPQ).finrank_eq] at hmapdim
      have hPdim := Submodule.finrank_quotient_add_finrank P
      have hQdim := Submodule.finrank_quotient_add_finrank Q.1
      have hQi : Module.finrank K (E ⧸ Q.1) = i := (Finset.mem_filter.mp hQ).2
      omega⟩
  have hmap : Set.MapsTo mapFiber (↑fiber.attach) (↑target) := by
    intro Q hQ
    simp [target]
  have hinj : Set.InjOn mapFiber (↑fiber.attach) := by
    intro Q hQ R hR hQR
    have hQ' := Q.2
    have hR' := R.2
    change Q.1 ∈ fiber at hQ'
    change R.1 ∈ fiber at hR'
    have hQmem := (Finset.mem_filter.mp hQ').1
    have hRmem := (Finset.mem_filter.mp hR').1
    have hPQ : P ≤ Q.1 := (Finset.mem_Ioc.mp hQmem).1.le
    have hPR : P ≤ R.1 := (Finset.mem_Ioc.mp hRmem).1.le
    have hm : Submodule.map P.mkQ Q.1 = Submodule.map P.mkQ R.1 :=
      congrArg Subtype.val hQR
    have hQmap : Submodule.comap P.mkQ (Submodule.map P.mkQ Q.1) = Q.1 := by
      rw [Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr hPQ
    have hRmap : Submodule.comap P.mkQ (Submodule.map P.mkQ R.1) = R.1 := by
      rw [Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr hPR
    apply Subtype.ext
    calc
      Q.1 = Submodule.comap P.mkQ (Submodule.map P.mkQ Q.1) := hQmap.symm
      _ = Submodule.comap P.mkQ (Submodule.map P.mkQ R.1) :=
        congrArg (Submodule.comap P.mkQ) hm
      _ = R.1 := hRmap
  have hcard := Finset.card_le_card_of_injOn mapFiber hmap hinj
  rw [Finset.card_attach] at hcard
  change fiber.card ≤ _ at hcard
  calc
    fiber.card ≤ Fintype.card {R : Submodule K (E ⧸ P) // Module.finrank K R = k-i} := by
      simpa [target] using hcard
    _ = Nat.card {R : Submodule K (E ⧸ P) // Module.finrank K R = k-i} := by
      symm
      exact Nat.card_eq_fintype_card
    _ ≤ Nat.card K ^ (Module.finrank K (E ⧸ P) * (k-i)) :=
      submodule_finrank_card_le (K := K) (E := E ⧸ P) (k-i)
    _ = Nat.card K ^ (k * (k-i)) := by rw [hPk]

/-- `|μ(⊥, P)| ≤ q^{2 (dim P)²}` for the Möbius function of the subspace lattice, `q = |K|`. -/
theorem mu_bot_natAbs_bound (P : Submodule K E) :
    Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) P) ≤
      Nat.card K ^ (2 * (Module.finrank K P)^2) := by
  classical
  have hall : ∀ k : ℕ, ∀ P : Submodule K E,
      Module.finrank K P = k →
      Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) P) ≤
        Nat.card K ^ (2 * k^2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P hPk
      by_cases hbot : P = (⊥ : Submodule K E)
      · subst P
        have hk0 : k = 0 := by simpa using hPk.symm
        subst k
        simp
      · let s : Finset (Submodule K E) := Finset.Ico (⊥ : Submodule K E) P
        have hrank (Q : Submodule K E) (hQ : Q ∈ s) :
            Module.finrank K Q ∈ Finset.range k := by
          change Q ∈ Finset.Ico (⊥ : Submodule K E) P at hQ
          have hlt : Q < P := (Finset.mem_Ico.mp hQ).2
          have hdim := Submodule.finrank_lt_finrank_of_lt hlt
          rw [hPk] at hdim
          exact Finset.mem_range.mpr hdim
        have hrec := IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne
          (𝕜 := ℤ) (a := (⊥ : Submodule K E)) (b := P) (Ne.symm hbot)
        rw [hrec, Int.natAbs_neg]
        have htri := Int.natAbs_sum_le s
          (fun Q : Submodule K E => IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q)
        have hqpos : 0 < Nat.card K := Nat.card_pos
        have hk0 : k ≠ 0 := by
          have hbotdim : Module.finrank K (⊥ : Submodule K E) = 0 := by simp
          intro hk0
          apply hbot
          apply (Submodule.finrank_eq_zero).mp
          simpa [hk0] using hPk
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
            (∑ Q ∈ (s.filter (fun Q : Submodule K E => Module.finrank K Q = i)),
              Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q)) ≤
              Nat.card K ^ (2 * k^2 - k) := by
          have hil : i < k := Finset.mem_range.mp hi
          have hcard := mu_rank_fiber_card_le (K := K) (E := E) P k i hPk hil
          have hinner : ∀ Q ∈ s.filter (fun Q : Submodule K E =>
              Module.finrank K Q = i),
              Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q) ≤
                Nat.card K ^ (2 * i^2) := by
            intro Q hQ
            have hQ' := (Finset.mem_filter.mp hQ).1
            change Q ∈ Finset.Ico (⊥ : Submodule K E) P at hQ'
            have hlt : Q < P := (Finset.mem_Ico.mp hQ').2
            have hdim := Submodule.finrank_lt_finrank_of_lt hlt
            rw [hPk] at hdim
            have hQi := (Finset.mem_filter.mp hQ).2
            simpa [hQi] using ih (Module.finrank K Q) hdim Q (by rfl)
          have hsum := Finset.sum_le_card_nsmul
            (s.filter (fun Q : Submodule K E => Module.finrank K Q = i))
            (fun Q : Submodule K E =>
              Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q))
            (Nat.card K ^ (2 * i^2)) hinner
          have hexp : 2 * i^2 + k * (k-i) ≤ 2*k^2-k :=
            mu_exponent_bound hil
          have hpow : Nat.card K ^ (2 * i^2) * Nat.card K ^ (k*(k-i)) ≤
              Nat.card K ^ (2*k^2-k) := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right hqpos hexp
          have hmul : (s.filter (fun Q : Submodule K E => Module.finrank K Q = i)).card *
              Nat.card K ^ (2*i^2) ≤ Nat.card K ^ (2*k^2-k) := by
            calc
              _ ≤ Nat.card K ^ (k*(k-i)) * Nat.card K ^ (2*i^2) := by
                gcongr
              _ = Nat.card K ^ (2*i^2) * Nat.card K ^ (k*(k-i)) := by ac_rfl
              _ ≤ _ := hpow
          simpa [nsmul_eq_mul] using hsum.trans hmul
        have hsumall := Finset.sum_le_card_nsmul
          (Finset.range k)
          (fun i => ∑ Q ∈ (s.filter (fun Q : Submodule K E => Module.finrank K Q = i)),
            Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q))
          (Nat.card K ^ (2*k^2-k)) hterm
        letI : Fintype K := Fintype.ofFinite _
        have hq2 : 2 ≤ Nat.card K := by
          have hi : Function.Injective (fun b : Bool => if b then (1 : K) else 0) := by
            intro a b hab
            cases a <;> cases b <;> simp_all
          have hc := Fintype.card_le_of_injective
            (fun b : Bool => if b then (1 : K) else 0) hi
          simpa [Nat.card_eq_fintype_card] using hc
        have hpowk : k ≤ Nat.card K ^ k := nat_le_pow_of_two_le hq2
        have hlast : k * Nat.card K ^ (2*k^2-k) ≤ Nat.card K ^ (2*k^2) := by
          calc
            _ ≤ Nat.card K ^ k * Nat.card K ^ (2*k^2-k) := Nat.mul_le_mul_right _ hpowk
            _ = Nat.card K ^ (2*k^2-k + k) := by
              rw [← Nat.pow_add]
              congr 1 <;> omega
            _ = Nat.card K ^ (2*k^2) := by
              have hkexp : k ≤ 2*k^2 := by nlinarith [Nat.zero_le (k*k)]
              rw [Nat.sub_add_cancel hkexp]
        calc
          _ ≤ ∑ Q ∈ s, Int.natAbs
              (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q) := by simpa [s] using htri
          _ = ∑ i ∈ Finset.range k, ∑ Q ∈ (s.filter
              (fun Q : Submodule K E => Module.finrank K Q = i)),
              Int.natAbs (IncidenceAlgebra.mu ℤ (⊥ : Submodule K E) Q) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to hrank _
          _ ≤ (Finset.range k).card • Nat.card K ^ (2*k^2-k) := hsumall
          _ = k • Nat.card K ^ (2*k^2-k) := by simp
          _ ≤ Nat.card K ^ (2*k^2) := by simpa [nsmul_eq_mul] using hlast
  simpa using hall (Module.finrank K P) P rfl

/-- `|μ(P, ⊤)| ≤ q^{2 (codim P)²}` for the Möbius function of the subspace lattice, `q = |K|`. -/
theorem mu_top_natAbs_bound (P : Submodule K E) :
    Int.natAbs (IncidenceAlgebra.mu ℤ P (⊤ : Submodule K E)) ≤
      Nat.card K ^ (2 * (Module.finrank K (E ⧸ P))^2) := by
  classical
  have hall : ∀ k : ℕ, ∀ P : Submodule K E,
      Module.finrank K (E ⧸ P) = k →
      Int.natAbs (IncidenceAlgebra.mu ℤ P (⊤ : Submodule K E)) ≤
        Nat.card K ^ (2 * k^2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P hPk
      by_cases htop : P = (⊤ : Submodule K E)
      · subst P
        have htopdim := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K E)
        rw [finrank_top] at htopdim
        have hkdim : Module.finrank K (E ⧸ (⊤ : Submodule K E)) = 0 := by omega
        have hk0 : k = 0 := hPk.symm.trans hkdim
        subst k
        simp [hkdim]
      · let s : Finset (Submodule K E) := Finset.Ioc P (⊤ : Submodule K E)
        have hrank (Q : Submodule K E) (hQ : Q ∈ s) :
            Module.finrank K (E ⧸ Q) ∈ Finset.range k := by
          change Q ∈ Finset.Ioc P (⊤ : Submodule K E) at hQ
          have hPQ : P < Q := (Finset.mem_Ioc.mp hQ).1
          have hdim := Submodule.finrank_lt_finrank_of_lt hPQ
          have hPdim := Submodule.finrank_quotient_add_finrank P
          have hQdim := Submodule.finrank_quotient_add_finrank Q
          have hQlt : Module.finrank K (E ⧸ Q) < k := by omega
          exact Finset.mem_range.mpr hQlt
        have hrec := IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne
          (𝕜 := ℤ) (a := P) (b := (⊤ : Submodule K E)) htop
        rw [hrec, Int.natAbs_neg]
        have htri := Int.natAbs_sum_le s
          (fun Q : Submodule K E => IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E))
        have hqpos : 0 < Nat.card K := Nat.card_pos
        have hk0 : k ≠ 0 := by
          intro hk0
          apply htop
          have hPdim := Submodule.finrank_quotient_add_finrank P
          rw [hPk, hk0] at hPdim
          apply Submodule.eq_top_of_finrank_eq
          omega
        have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
            (∑ Q ∈ (s.filter (fun Q : Submodule K E =>
                Module.finrank K (E ⧸ Q) = i)),
              Int.natAbs (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E))) ≤
              Nat.card K ^ (2 * k^2 - k) := by
          have hil : i < k := Finset.mem_range.mp hi
          have hcard := mu_top_rank_fiber_card_le (K := K) (E := E) P k i hPk hil
          have hinner : ∀ Q ∈ s.filter (fun Q : Submodule K E =>
              Module.finrank K (E ⧸ Q) = i),
              Int.natAbs (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E)) ≤
                Nat.card K ^ (2 * i^2) := by
            intro Q hQ
            have hQ' := (Finset.mem_filter.mp hQ).1
            change Q ∈ Finset.Ioc P (⊤ : Submodule K E) at hQ'
            have hPQ : P < Q := (Finset.mem_Ioc.mp hQ').1
            have hdim := Submodule.finrank_lt_finrank_of_lt hPQ
            have hPdim := Submodule.finrank_quotient_add_finrank P
            have hQdim := Submodule.finrank_quotient_add_finrank Q
            have hQi := (Finset.mem_filter.mp hQ).2
            have hdim' : Module.finrank K (E ⧸ Q) < k := by omega
            simpa [hQi] using ih (Module.finrank K (E ⧸ Q)) hdim' Q (by rfl)
          have hsum := Finset.sum_le_card_nsmul
            (s.filter (fun Q : Submodule K E =>
              Module.finrank K (E ⧸ Q) = i))
            (fun Q : Submodule K E =>
              Int.natAbs (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E)))
            (Nat.card K ^ (2 * i^2)) hinner
          have hexp : 2 * i^2 + k * (k-i) ≤ 2*k^2-k :=
            mu_exponent_bound hil
          have hpow : Nat.card K ^ (2 * i^2) * Nat.card K ^ (k*(k-i)) ≤
              Nat.card K ^ (2*k^2-k) := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right hqpos hexp
          have hmul : (s.filter (fun Q : Submodule K E =>
              Module.finrank K (E ⧸ Q) = i)).card * Nat.card K ^ (2*i^2) ≤
              Nat.card K ^ (2*k^2-k) := by
            calc
              _ ≤ Nat.card K ^ (k*(k-i)) * Nat.card K ^ (2*i^2) := by
                gcongr
              _ = Nat.card K ^ (2*i^2) * Nat.card K ^ (k*(k-i)) := by ac_rfl
              _ ≤ _ := hpow
          simpa [nsmul_eq_mul] using hsum.trans hmul
        have hsumall := Finset.sum_le_card_nsmul
          (Finset.range k)
          (fun i => ∑ Q ∈ (s.filter (fun Q : Submodule K E =>
              Module.finrank K (E ⧸ Q) = i)),
            Int.natAbs (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E)))
          (Nat.card K ^ (2*k^2-k)) hterm
        letI : Fintype K := Fintype.ofFinite _
        have hq2 : 2 ≤ Nat.card K := by
          have hi : Function.Injective (fun b : Bool => if b then (1 : K) else 0) := by
            intro a b hab
            cases a <;> cases b <;> simp_all
          have hc := Fintype.card_le_of_injective
            (fun b : Bool => if b then (1 : K) else 0) hi
          simpa [Nat.card_eq_fintype_card] using hc
        have hpowk : k ≤ Nat.card K ^ k := nat_le_pow_of_two_le hq2
        have hlast : k * Nat.card K ^ (2*k^2-k) ≤ Nat.card K ^ (2*k^2) := by
          calc
            _ ≤ Nat.card K ^ k * Nat.card K ^ (2*k^2-k) := Nat.mul_le_mul_right _ hpowk
            _ = Nat.card K ^ (2*k^2-k + k) := by
              rw [← Nat.pow_add]
              congr 1 <;> omega
            _ = Nat.card K ^ (2*k^2) := by
              have hkexp : k ≤ 2*k^2 := by nlinarith [Nat.zero_le (k*k)]
              rw [Nat.sub_add_cancel hkexp]
        calc
          _ ≤ ∑ Q ∈ s, Int.natAbs
              (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E)) := by simpa [s] using htri
          _ = ∑ i ∈ Finset.range k, ∑ Q ∈ (s.filter
              (fun Q : Submodule K E => Module.finrank K (E ⧸ Q) = i)),
              Int.natAbs (IncidenceAlgebra.mu ℤ Q (⊤ : Submodule K E)) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to hrank _
          _ ≤ (Finset.range k).card • Nat.card K ^ (2*k^2-k) := hsumall
          _ = k • Nat.card K ^ (2*k^2-k) := by simp
          _ ≤ Nat.card K ^ (2*k^2) := by simpa [nsmul_eq_mul] using hlast
  simpa using hall (Module.finrank K (E ⧸ P)) P rfl

end Grassmann.EKL
