import PCP.BenSassonSudan.Bivariate.Testing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace PCP.RSPCPP

open BenSassonSudan

noncomputable section
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def psYPoly (E : MvPolynomial (Fin 2) F) : Polynomial (MvPolynomial (Fin 1) F) :=
  MvPolynomial.finSuccEquiv F 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)

def psXPoly (E : MvPolynomial (Fin 2) F) : Polynomial (MvPolynomial (Fin 1) F) :=
  MvPolynomial.finSuccEquiv F 1 E

theorem psAgreementSliceX_eq_map (b : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceX b E =
      Polynomial.map (MvPolynomial.eval ![b]) (psXPoly E) := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 0 then Polynomial.X else Polynomial.C b)
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (Polynomial.mapRingHom (MvPolynomial.eval ![b])).comp
      (MvPolynomial.finSuccEquiv F 1).toRingEquiv.toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp [Polynomial.map_X]
      · dsimp [f, g]
        have hone : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
        rw [hone, MvPolynomial.finSuccEquiv_X_succ]
        simp [Polynomial.map_C]
  change f E = g E
  rw [hfg]

theorem psAgreementSliceY_swap_eq_sliceX
    (b : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceY b (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
      psAgreementSliceX b E := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 1 then Polynomial.X else Polynomial.C b)).comp
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 0 then Polynomial.X else Polynomial.C b)
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp [MvPolynomial.rename_C]
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
        simp
      · dsimp [f, g]
        rw [MvPolynomial.rename_X, Equiv.swap_apply_right]
        simp
  change f E = g E
  rw [hfg]

theorem psAgreementSliceY_eq_map (a : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceY a E =
      Polynomial.map (MvPolynomial.eval ![a]) (psYPoly E) := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 1 then Polynomial.X else Polynomial.C a)
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (Polynomial.mapRingHom (MvPolynomial.eval ![a])).comp
      ((MvPolynomial.finSuccEquiv F 1).toRingEquiv.toRingHom.comp
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom)
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply,
        Polynomial.map_C]
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.rename_X]
        rw [Equiv.swap_apply_left]
        have hone : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
        rw [hone]
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [Polynomial.map_C]
      · dsimp [f, g]
        rw [MvPolynomial.rename_X]
        rw [Equiv.swap_apply_right]
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp [Polynomial.map_X]
  change f E = g E
  rw [hfg]

theorem ps_unique_eval (a : F) (L : MvPolynomial (Fin 1) F) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval a =
      MvPolynomial.eval ![a] L := by
  change
    ((MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval₂ (RingHom.id F) a) =
      MvPolynomial.eval₂ (RingHom.id F) ![a] L
  have hv : (fun _ : Fin 1 => a) = ![a] := by
    funext i
    fin_cases i <;> simp
  rw [← hv]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv

theorem ps_unique_natDegree_le (L : MvPolynomial (Fin 1) F) (u : ℕ)
    (hL : MvPolynomial.degreeOf 0 L ≤ u) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).natDegree ≤ u := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 1) n ∈ L.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hdeg := (MvPolynomial.degreeOf_le_iff.mp hL)
    (Finsupp.single (0 : Fin 1) n) hmem
  have hdeg' : n ≤ u := by simpa using hdeg
  omega

def psYLeadingPolynomial (E : MvPolynomial (Fin 2) F) (v : ℕ) : Polynomial F :=
  MvPolynomial.uniqueAlgEquiv F (Fin 1) ((psYPoly E).coeff v)

theorem ps_sliceY_degree_drop_card_le
    (S : Finset F) (E : MvPolynomial (Fin 2) F) (u v : ℕ)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v) :
    (S.filter (fun a => (psAgreementSliceY a E).natDegree < v)).card ≤ u := by
  let L : MvPolynomial (Fin 1) F := (psYPoly E).coeff v
  let p : Polynomial F := psYLeadingPolynomial E v
  have hswap₀ : MvPolynomial.degreeOf 1
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
      MvPolynomial.degreeOf 0 E := by
    exact MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 0
  have hLdeg : MvPolynomial.degreeOf 0 L ≤ u := by
    dsimp [L, psYPoly]
    calc
      MvPolynomial.degreeOf 0
          ((MvPolynomial.finSuccEquiv F 1
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)).coeff v) ≤
          MvPolynomial.degreeOf 1
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) :=
        MvPolynomial.degreeOf_coeff_finSuccEquiv
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) 0 v
      _ = MvPolynomial.degreeOf 0 E := hswap₀
      _ ≤ u := hE₀
  have hYpoly : psYPoly E ≠ 0 := by
    intro hzero
    apply hE
    apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective)
    apply (MvPolynomial.finSuccEquiv F 1).injective
    exact hzero
  have hYnat : (psYPoly E).natDegree = v := by
    dsimp [psYPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have hswap₁ : MvPolynomial.degreeOf 0
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
        MvPolynomial.degreeOf 1 E := by
      exact MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 1
    exact hswap₁.trans hE₁
  have hLne : L ≠ 0 := by
    intro hzero
    have hlead : (psYPoly E).coeff (psYPoly E).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hYpoly
    rw [hYnat] at hlead
    exact hlead hzero
  have hp : p ≠ 0 := by
    intro hzero
    apply hLne
    exact (MvPolynomial.uniqueAlgEquiv F (Fin 1)).injective hzero
  have hpdeg : p.natDegree ≤ u := by
    exact ps_unique_natDegree_le L u hLdeg
  let Z : Finset F := S.filter (fun a =>
    (psAgreementSliceY a E).natDegree < v)
  have hroots : Z.val ⊆ p.roots := by
    intro a ha
    have haZ : a ∈ Z := by simpa using ha
    have hdrop : (psAgreementSliceY a E).natDegree < v :=
      (Finset.mem_filter.mp haZ).2
    have hcoeff : (psAgreementSliceY a E).coeff v = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdrop
    have hmap := congrArg (fun q : Polynomial F => q.coeff v)
      (psAgreementSliceY_eq_map a E)
    rw [Polynomial.coeff_map] at hmap
    have hLeval : MvPolynomial.eval ![a] L = 0 := by
      rw [← hmap]
      exact hcoeff
    apply (Polynomial.mem_roots hp).2
    change p.eval a = 0
    change (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval a = 0
    rw [ps_unique_eval]
    exact hLeval
  have hcard := Polynomial.card_le_degree_of_subset_roots hroots
  simpa [Z] using hcard.trans hpdeg

/-! The following scratch section checks the coefficient-polynomial resultant
argument before it is promoted to the production theorem. -/

theorem ps_degreeOf_resultant_le_of_coeff_degree
    (f g : Polynomial (MvPolynomial (Fin 1) F)) (m n t s : ℕ)
    (hf : ∀ i : ℕ, MvPolynomial.degreeOf 0 (f.coeff i) ≤ t)
    (hg : ∀ i : ℕ, MvPolynomial.degreeOf 0 (g.coeff i) ≤ s) :
    MvPolynomial.degreeOf 0 (Polynomial.resultant f g m n) ≤ m * s + n * t := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le 0 (Finset.univ : Finset (Equiv.Perm (Fin (m + n)))) _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  calc
    MvPolynomial.degreeOf 0
        (Equiv.Perm.sign σ • ∏ i : Fin (m + n),
          (Polynomial.sylvester f g m n) (σ i) i) ≤
        MvPolynomial.degreeOf 0
          (∏ i : Fin (m + n), (Polynomial.sylvester f g m n) (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · rw [hsign, one_smul]
      · simpa [hsign, Units.neg_smul] using
          (le_rfl : MvPolynomial.degreeOf 0
            (∏ i : Fin (m + n), (Polynomial.sylvester f g m n) (σ i) i) ≤
            MvPolynomial.degreeOf 0
              (∏ i : Fin (m + n), (Polynomial.sylvester f g m n) (σ i) i))
    _ ≤ ∑ i : Fin (m + n), MvPolynomial.degreeOf 0
          ((Polynomial.sylvester f g m n) (σ i) i) := by
      simpa using MvPolynomial.degreeOf_prod_le 0
        (Finset.univ : Finset (Fin (m + n)))
        (fun i : Fin (m + n) => (Polynomial.sylvester f g m n) (σ i) i)
    _ ≤ m * s + n * t := by
      rw [Fin.sum_univ_add]
      refine Nat.add_le_add ?_ ?_
      · calc
          (∑ i : Fin m, MvPolynomial.degreeOf 0
              ((Polynomial.sylvester f g m n) (σ (Fin.castAdd n i))
                (Fin.castAdd n i))) ≤ ∑ _i : Fin m, s := by
            exact Finset.sum_le_sum fun i _ => by
              simp [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
              split_ifs
              · exact hg _
              · simp
          _ = m * s := by simp
      · calc
          (∑ i : Fin n, MvPolynomial.degreeOf 0
              ((Polynomial.sylvester f g m n) (σ (Fin.natAdd m i))
                (Fin.natAdd m i))) ≤ ∑ _i : Fin n, t := by
            exact Finset.sum_le_sum fun i _ => by
              simp [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
              split_ifs
              · exact hf _
              · simp
          _ = n * t := by simp

theorem ps_resultant_bounded_slice_factor
    (b : F) (E P : MvPolynomial (Fin 2) F) (d u : ℕ)
    (hE : (psXPoly E).natDegree ≤ u)
    (q : Polynomial F) (hq : q.natDegree ≤ d)
    (hslice : psAgreementSliceX b P = q * psAgreementSliceX b E) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ^ u ∣
      Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) := by
  let φ : MvPolynomial (Fin 1) F →+* F := MvPolynomial.eval ![b]
  let Q : Polynomial (MvPolynomial (Fin 1) F) :=
    q.map (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
  let H : Polynomial (MvPolynomial (Fin 1) F) :=
    psXPoly P - psXPoly E * Q
  have hQmap : Polynomial.map φ Q = q := by
    ext i
    simp [Q, φ]
  have hmapH : Polynomial.map φ H = 0 := by
    calc
      Polynomial.map φ H = Polynomial.map φ (psXPoly P) -
          Polynomial.map φ (psXPoly E) * Polynomial.map φ Q := by
        simp [H, Polynomial.map_sub, Polynomial.map_mul]
      _ = psAgreementSliceX b P - psAgreementSliceX b E * q := by
        rw [psAgreementSliceX_eq_map, psAgreementSliceX_eq_map, hQmap]
      _ = 0 := by rw [hslice]; ring
  have hcoeff_dvd : ∀ i : ℕ,
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ∣ H.coeff i := by
    intro i
    let ρ : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
      MvPolynomial.uniqueAlgEquiv F (Fin 1)
    let r : MvPolynomial (Fin 1) F :=
      MvPolynomial.X 0 - MvPolynomial.C b
    have hrho : ρ r = Polynomial.X - Polynomial.C b := by
      simp [ρ, r]
    have hcoeff_eval : MvPolynomial.eval ![b] (H.coeff i) = 0 := by
      have hi := congrArg (fun p : Polynomial F => p.coeff i) hmapH
      simpa [φ] using hi
    have hroot : (ρ (H.coeff i)).eval b = 0 := by
      rw [ps_unique_eval]
      exact hcoeff_eval
    obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr (by
      change (ρ (H.coeff i)).eval b = 0
      exact hroot)
    refine ⟨ρ.symm k, ?_⟩
    apply ρ.injective
    rw [map_mul, hrho, ρ.apply_symm_apply]
    exact hk
  have hHdvd :
      Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ∣ H := by
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hcoeff_dvd
  obtain ⟨S, hS⟩ := hHdvd
  have hdecomp : psXPoly P =
      Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S +
        psXPoly E * Q := by
    calc
      psXPoly P = H + psXPoly E * Q := by simp [H]
      _ = Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S +
          psXPoly E * Q := by rw [hS]
  have hQdeg : Q.natDegree ≤ d := by
    simpa [Q] using hq
  have hres : Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) =
      Polynomial.resultant (psXPoly E)
        (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S)
        u (d + u) := by
    rw [hdecomp, Polynomial.resultant_add_mul_right]
    · omega
    · exact hE
  refine ⟨Polynomial.resultant (psXPoly E) S u (d + u), ?_⟩
  calc
    Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) =
        Polynomial.resultant (psXPoly E)
          (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S)
          u (d + u) := hres
    _ = (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ^ u *
        Polynomial.resultant (psXPoly E) S u (d + u) := by
      rw [Polynomial.resultant_C_mul_right]

theorem ps_isCoprime_linear_monomials (a b : F) (hab : a ≠ b) :
    IsCoprime (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 1) F)
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) := by
  let ρ : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
    MvPolynomial.uniqueAlgEquiv F (Fin 1)
  have ha : ρ (MvPolynomial.X 0 - MvPolynomial.C a) =
      Polynomial.X - Polynomial.C a := by simp [ρ]
  have hb : ρ (MvPolynomial.X 0 - MvPolynomial.C b) =
      Polynomial.X - Polynomial.C b := by simp [ρ]
  have hpoly : IsCoprime (Polynomial.X - Polynomial.C a)
      (Polynomial.X - Polynomial.C b) := by
    exact (Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id) hab
  rcases hpoly with ⟨x, y, hxy⟩
  refine ⟨ρ.symm x, ρ.symm y, ?_⟩
  apply ρ.injective
  simpa [ha, hb] using hxy

theorem ps_resultant_product_bounded_slice_factors
    (S : Finset F) (E P : MvPolynomial (Fin 2) F) (d u : ℕ)
    (hE : (psXPoly E).natDegree ≤ u)
    (hcol : ∀ b : S, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧ psAgreementSliceX (b : F) P =
        q * psAgreementSliceX (b : F) E) :
    (∏ b ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) ∣
        Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact (ps_isCoprime_linear_monomials (a : F) (b : F)
      (by simpa using hab)).pow
  · intro b hb
    obtain ⟨q, hq, hslice⟩ := hcol ⟨b, hb⟩
    exact ps_resultant_bounded_slice_factor (b : F) E P d u hE q hq hslice

theorem ps_resultant_product_factor_degree
    (S : Finset F) (u : ℕ) :
    MvPolynomial.degreeOf 0
        (∏ b ∈ S,
          (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) =
      S.card * u := by
  classical
  let r : F → MvPolynomial (Fin 1) F := fun b =>
    MvPolynomial.X 0 - MvPolynomial.C b
  have hrdeg : ∀ b : F, MvPolynomial.degreeOf 0 (r b) = 1 := by
    intro b
    dsimp [r]
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simp
  have hrne : ∀ b : F, r b ≠ 0 := by
    intro b hzero
    have := hrdeg b
    rw [hzero] at this
    simp at this
  change MvPolynomial.degreeOf 0 (∏ b ∈ S, (r b) ^ u) = _
  rw [MvPolynomial.degreeOf_prod_eq S]
  · simp [MvPolynomial.degreeOf_pow_eq, hrdeg, hrne]
  · intro b hb
    exact pow_ne_zero _ (hrne b)

theorem ps_linear_factor_ne_zero (b : F) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ≠ 0 := by
  intro hzero
  have hdeg : MvPolynomial.degreeOf 0
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) = 1 := by
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simp
  rw [hzero] at hdeg
  simp at hdeg

theorem ps_resultantY_product_bounded_slice_factors
    (S : Finset F) (E P : MvPolynomial (Fin 2) F) (e v : ℕ)
    (hE : (psYPoly E).natDegree ≤ v)
    (hrow : ∀ a : S, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceY (a : F) P =
        q * psAgreementSliceY (a : F) E) :
    (∏ a ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ∣
        Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v) := by
  let swap : Fin 2 → Fin 2 := Equiv.swap (0 : Fin 2) 1
  have hcomp : swap ∘ swap = id := by
    funext i
    fin_cases i <;> rfl
  have hswap : ∀ G : MvPolynomial (Fin 2) F,
      MvPolynomial.rename swap (MvPolynomial.rename swap G) = G := by
    intro G
    rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
    rfl
  have hcol : ∀ a : S, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceX (a : F)
        (MvPolynomial.rename swap P) =
        q * psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
    intro a
    obtain ⟨q, hq, hslice⟩ := hrow a
    refine ⟨q, hq, ?_⟩
    have hP' := psAgreementSliceY_swap_eq_sliceX (a : F)
      (MvPolynomial.rename swap P)
    have hE' := psAgreementSliceY_swap_eq_sliceX (a : F)
      (MvPolynomial.rename swap E)
    have hP'' : psAgreementSliceY (a : F) P =
        psAgreementSliceX (a : F) (MvPolynomial.rename swap P) := by
      calc
        psAgreementSliceY (a : F) P =
            psAgreementSliceY (a : F)
              (MvPolynomial.rename swap (MvPolynomial.rename swap P)) := by
          rw [hswap]
        _ = psAgreementSliceX (a : F) (MvPolynomial.rename swap P) := hP'
    have hE'' : psAgreementSliceY (a : F) E =
        psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
      calc
        psAgreementSliceY (a : F) E =
            psAgreementSliceY (a : F)
              (MvPolynomial.rename swap (MvPolynomial.rename swap E)) := by
          rw [hswap]
        _ = psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := hE'
    calc
      psAgreementSliceX (a : F) (MvPolynomial.rename swap P) =
          psAgreementSliceY (a : F) P := hP''.symm
      _ = q * psAgreementSliceY (a : F) E := hslice
      _ = q * psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
        rw [hE''.symm]
  change (∏ a ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ∣
        Polynomial.resultant (psXPoly (MvPolynomial.rename swap E))
          (psXPoly (MvPolynomial.rename swap P)) v (e + v)
  exact ps_resultant_product_bounded_slice_factors S
    (MvPolynomial.rename swap E) (MvPolynomial.rename swap P) e v hE hcol

theorem ps_coprime_resultant_divisibility
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e u v : ℕ) (P E : MvPolynomial (Fin 2) F)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E = u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v)
    (hP₀ : MvPolynomial.degreeOf 0 P = d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P = e + v)
    (hrow : ∀ a : A, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceY (a : F) P =
        q * psAgreementSliceY (a : F) E)
    (hcol : ∀ b : B, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧ psAgreementSliceX (b : F) P =
        q * psAgreementSliceX (b : F) E)
    (hcopX : IsCoprime (psXPoly E) (psXPoly P))
    (hcopY : IsCoprime (psYPoly E) (psYPoly P))
    (hglobal : (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
      (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) < 1) :
    E ∣ P := by
  have hEX : (psXPoly E).natDegree = u := by
    dsimp [psXPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hE₀
  have hPX : (psXPoly P).natDegree = d + u := by
    dsimp [psXPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hP₀
  have hEY : (psYPoly E).natDegree = v := by
    dsimp [psYPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have hswap := MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1 (p := E)
    calc
      MvPolynomial.degreeOf 0
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
          MvPolynomial.degreeOf 1 E := by simpa using hswap
      _ = v := hE₁
  have hPY : (psYPoly P).natDegree = e + v := by
    dsimp [psYPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have hswap := MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1 (p := P)
    calc
      MvPolynomial.degreeOf 0
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) =
          MvPolynomial.degreeOf 1 P := by simpa using hswap
      _ = e + v := hP₁
  have hresXne : Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) ≠ 0 := by
    simpa [hEX, hPX] using Polynomial.resultant_ne_zero (psXPoly E) (psXPoly P) hcopX
  have hresYne : Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v) ≠ 0 := by
    simpa [hEY, hPY] using Polynomial.resultant_ne_zero (psYPoly E) (psYPoly P) hcopY
  have hEXle : (psXPoly E).natDegree ≤ u := hEX.le
  have hEYle : (psYPoly E).natDegree ≤ v := hEY.le
  have hprodX := ps_resultant_product_bounded_slice_factors B E P d u hEXle hcol
  have hprodY := ps_resultantY_product_bounded_slice_factors A E P e v hEYle hrow
  have hprodXdeg : MvPolynomial.degreeOf 0
      (∏ b ∈ B,
        (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) =
      B.card * u := ps_resultant_product_factor_degree B u
  have hprodYdeg : MvPolynomial.degreeOf 0
      (∏ a ∈ A,
        (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) =
      A.card * v := ps_resultant_product_factor_degree A v
  have hresXdeg : MvPolynomial.degreeOf 0
      (Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u)) ≤
      u * (e + v) + (d + u) * v := by
    apply ps_degreeOf_resultant_le_of_coeff_degree
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv E 0 i).trans_eq hE₁
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P 0 i).trans_eq hP₁
  have hresYdeg : MvPolynomial.degreeOf 0
      (Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v)) ≤
      v * (d + u) + (e + v) * u := by
    apply ps_degreeOf_resultant_le_of_coeff_degree
    · intro i
      have hcoeff := MvPolynomial.degreeOf_coeff_finSuccEquiv
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) 0 i
      have hswap := MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 0 (p := E)
      exact (hcoeff.trans_eq (by simpa using hswap)).trans hE₀.le
    · intro i
      have hcoeff := MvPolynomial.degreeOf_coeff_finSuccEquiv
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) 0 i
      have hswap := MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 0 (p := P)
      exact (hcoeff.trans_eq (by simpa using hswap)).trans hP₀.le
  have hrootX : B.card * u ≤ u * (e + v) + (d + u) * v := by
    rcases hprodX with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hQ
      exact hresXne hQ
    have hfactorXne : (∏ b ∈ B,
        (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).2
      intro b hb
      exact pow_ne_zero _ (ps_linear_factor_ne_zero (b : F))
    have hdeg := MvPolynomial.degreeOf_mul_eq
      (n := 0) hfactorXne hQne
    rw [← hQ, hprodXdeg] at hdeg
    calc
      B.card * u ≤ B.card * u + MvPolynomial.degreeOf 0 Q := by omega
      _ = MvPolynomial.degreeOf 0
          (Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u)) := hdeg.symm
      _ ≤ u * (e + v) + (d + u) * v := hresXdeg
  have hrootY : A.card * v ≤ v * (d + u) + (e + v) * u := by
    rcases hprodY with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hQ
      exact hresYne hQ
    have hfactorYne : (∏ a ∈ A,
        (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).2
      intro a ha
      exact pow_ne_zero _ (ps_linear_factor_ne_zero (a : F))
    have hdeg := MvPolynomial.degreeOf_mul_eq
      (n := 0) hfactorYne hQne
    rw [← hQ, hprodYdeg] at hdeg
    calc
      A.card * v ≤ A.card * v + MvPolynomial.degreeOf 0 Q := by omega
      _ = MvPolynomial.degreeOf 0
          (Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v)) := hdeg.symm
      _ ≤ v * (d + u) + (e + v) * u := hresYdeg
  let D : ℕ := u * (e + v) + (d + u) * v
  have hDzero : D = 0 := by
    by_contra hD
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD
    have hAd : 0 < A.card := Finset.card_pos.mpr hA
    have hBd : 0 < B.card := Finset.card_pos.mpr hB
    have hAreal : (0 : ℝ) < A.card := by exact_mod_cast hAd
    have hBreal : (0 : ℝ) < B.card := by exact_mod_cast hBd
    have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hrootXreal : (u : ℝ) * (B.card : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (by simpa [Nat.mul_comm] using hrootX)
    have hrootYreal : (v : ℝ) * (A.card : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (by simpa [Nat.mul_comm, Nat.add_comm] using hrootY)
    have hu_le : (u : ℝ) ≤ (D : ℝ) / (B.card : ℝ) := by
      apply (le_div_iff₀ hBreal).2
      nlinarith [hrootXreal]
    have hv_le : (v : ℝ) ≤ (D : ℝ) / (A.card : ℝ) := by
      apply (le_div_iff₀ hAreal).2
      nlinarith [hrootYreal]
    have hthreshold : ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
        ((e + v : ℕ) : ℝ) / (B.card : ℝ) < 1 := by
      calc
        ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
              ((e + v : ℕ) : ℝ) / (B.card : ℝ) =
            (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
              (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) := by
          norm_num [Nat.cast_add]
          ring
        _ < 1 := hglobal
    have hDupper : (D : ℝ) ≤
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
          ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) := by
      calc
        (D : ℝ) = ((d + u : ℕ) : ℝ) * (v : ℝ) +
            ((e + v : ℕ) : ℝ) * (u : ℝ) := by
          dsimp [D]
          norm_num [Nat.cast_add, Nat.cast_mul]
          ring
        _ ≤ ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
            ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) := by
          gcongr
    have hDstrict :
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
          ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) < D := by
      have hmul := mul_lt_mul_of_pos_right hthreshold hDreal
      calc
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
              ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) =
            (((d + u : ℕ) : ℝ) / (A.card : ℝ) +
              ((e + v : ℕ) : ℝ) / (B.card : ℝ)) * (D : ℝ) := by
          ring
        _ < (1 : ℝ) * (D : ℝ) := hmul
        _ = D := by ring
    linarith
  have hu0 : u = 0 := by
    have h' : B.card * u ≤ D := by
      change B.card * u ≤ u * (e + v) + (d + u) * v
      exact hrootX
    rw [hDzero] at h'
    have hBcard : 0 < B.card := Finset.card_pos.mpr hB
    have hprod : B.card * u = 0 := Nat.eq_zero_of_le_zero h'
    rcases Nat.mul_eq_zero.mp hprod with hBzero | hu
    · exact False.elim (Nat.ne_of_gt hBcard hBzero)
    · exact hu
  have hv0 : v = 0 := by
    have h' : A.card * v ≤ D := by
      change A.card * v ≤ u * (e + v) + (d + u) * v
      simpa [Nat.mul_comm, Nat.add_comm] using hrootY
    rw [hDzero] at h'
    have hAcard : 0 < A.card := Finset.card_pos.mpr hA
    have hprod : A.card * v = 0 := Nat.eq_zero_of_le_zero h'
    rcases Nat.mul_eq_zero.mp hprod with hAzero | hv
    · exact False.elim (Nat.ne_of_gt hAcard hAzero)
    · exact hv
  have hEvars : E.vars = ∅ := by
    ext i
    fin_cases i
    · simp [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hE₀, hu0]
    · simp [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hE₁, hv0]
  have hEc : E = MvPolynomial.C (E.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp hEvars
  have hc : E.coeff 0 ≠ 0 := by
    intro hc
    apply hE
    rw [hEc, hc]
    simp
  let c : F := E.coeff 0
  have hEc' : E = MvPolynomial.C c := by simpa [c] using hEc
  have hc' : c ≠ 0 := by simpa [c] using hc
  refine ⟨MvPolynomial.C c⁻¹ * P, ?_⟩
  rw [hEc']
  simp only [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc',
    MvPolynomial.C_1, one_mul]

end
end PCP.RSPCPP
