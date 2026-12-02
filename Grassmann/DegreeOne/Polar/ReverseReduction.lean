import Grassmann.DegreeOne.Polar.PointFibres

/-!
# Reversing polar point operations
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}

/-- The condition for a flat to belong to a finite union of point fibres. -/
abbrev meetsPointFamily (P : Finset (LinFlat (ZMod 2) V 1)) (S : IsotropicSpace Q k) : Prop :=
  ∃ p ∈ P, p.carrier ≤ S.1.carrier

lemma meetsPointFamily_insert (p : LinFlat (ZMod 2) V 1)
    (P : Finset (LinFlat (ZMod 2) V 1)) (S : IsotropicSpace Q k) :
    meetsPointFamily (insert p P) S ↔ meetsPointFamily P S ∨ p.carrier ≤ S.1.carrier := by
  constructor
  · rintro ⟨q, hq, hqS⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inr hqS
    · exact Or.inl ⟨q, hq, hqS⟩
  · rintro (⟨q, hq, hqS⟩ | hpS)
    · exact ⟨q, Finset.mem_insert_of_mem hq, hqS⟩
    · exact ⟨p, Finset.mem_insert_self _ _, hpS⟩

lemma IsPairwiseNoncollinearPoints.mono {P R : Finset (LinFlat (ZMod 2) V 1)}
    (hR : IsPairwiseNoncollinearPoints Q R) (hPR : P ⊆ R) :
    IsPairwiseNoncollinearPoints Q P :=
  ⟨fun p hp => hR.1 p (hPR hp), fun p hp q hq => hR.2 p (hPR hp) q (hPR hq)⟩

lemma polarPerp_comm (p q : LinFlat (ZMod 2) V 1) :
    PolarPerp Q p q ↔ PolarPerp Q q p := by
  have hswap (r s : LinFlat (ZMod 2) V 1) (h : PolarPerp Q r s) :
      PolarPerp Q s r := by
    intro x hx y hy
    simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y] using h y hy x hx
  exact ⟨hswap p q, hswap q p⟩

lemma IsPairwiseNoncollinearPoints.insert_of_not_perp {P : Finset (LinFlat (ZMod 2) V 1)}
    (hP : IsPairwiseNoncollinearPoints Q P) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hperp : ∀ q ∈ P, ¬PolarPerp Q p q) :
    IsPairwiseNoncollinearPoints Q (insert p P) := by
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hP.1 q hq
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haP
    · rcases Finset.mem_insert.mp hb with rfl | hbP
      · exact (hab rfl).elim
      · exact hperp b hbP
    · rcases Finset.mem_insert.mp hb with rfl | hbP
      · exact fun h => hperp a haP ((polarPerp_comm a b).mp h)
      · exact hP.2 a haP b hbP hab

lemma indicator_add_point {f : IsotropicSpace Q k → ℝ}
    (p : LinFlat (ZMod 2) V 1) (B : IsotropicSpace Q k → Prop) [DecidablePred B]
    (hf : ∀ S, f S = if B S then 1 else 0)
    (hzero : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 0)
    (S : IsotropicSpace Q k) :
    f S + GrassmannGraph.pointIndicator p S.1 = if B S ∨ p.carrier ≤ S.1.carrier then 1 else 0 := by
  by_cases hpS : p.carrier ≤ S.1.carrier
  · simp [GrassmannGraph.pointIndicator, hpS, hzero S hpS]
  · simp [GrassmannGraph.pointIndicator, hpS, hf]

lemma indicator_sub_point {f : IsotropicSpace Q k → ℝ}
    (p : LinFlat (ZMod 2) V 1) (B : IsotropicSpace Q k → Prop) [DecidablePred B]
    (hf : ∀ S, f S = if B S then 1 else 0)
    (hone : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 1)
    (S : IsotropicSpace Q k) :
    f S - GrassmannGraph.pointIndicator p S.1 = if B S ∧ ¬p.carrier ≤ S.1.carrier then 1 else 0 := by
  by_cases hpS : p.carrier ≤ S.1.carrier
  · simp [GrassmannGraph.pointIndicator, hpS, hone S hpS]
  · simp [GrassmannGraph.pointIndicator, hpS, hf]

variable [Fintype V]

lemma disjoint_point_fibre_not_perp_of_support
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (f : IsotropicSpace Q k → ℝ)
    (p q : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (hq : IsIsotropicSubmodule Q q.carrier)
    (hzero : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 0)
    (hone : ∀ S : IsotropicSpace Q k, q.carrier ≤ S.1.carrier → f S = 1) :
    ¬PolarPerp Q p q := by
  intro hperp
  obtain ⟨S, hpS, hqS⟩ := (polarPerp_iff_exists_isotropic_flat hV Q hQ p q hp hq hk hkn).mp hperp
  linarith [hzero S hpS, hone S hqS]

lemma point_outside_hyperplane_of_zero_on_fibre
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 1 ≤ k) (hkn : k < n) (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (H : LinFlat (ZMod 2) V (2 * n - 1))
    (hzero : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 0)
    (hone : ∀ S : IsotropicSpace Q k, S.1.carrier ≤ H.carrier → f S = 1) :
    ¬p.carrier ≤ H.carrier := by
  intro hpH
  obtain ⟨S, hpS, hSH⟩ :=
    exists_isotropic_flat_through_point_in_hyperplane hV Q hQ p hp hk hkn H hpH
  linarith [hzero S hpS, hone S hSH]

-- Match the classical decision procedure in the degenerate-hyperplane form.
attribute [-instance] Fintype.decidableForallFintype in
/-- Adding a disjoint point fibre to a positive form preserves the list
of positive forms. -/
theorem isPolarTrivialForm_add_point
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : k < n) (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (hzero : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 0)
    (hf : IsPolarTrivialForm Q n k f) :
    IsPolarTrivialForm Q n k (fun S => f S + GrassmannGraph.pointIndicator p S.1) := by
  have hadd (B : IsotropicSpace Q k → Prop) [DecidablePred B] (P : Finset (LinFlat (ZMod 2) V 1))
      (hP : IsPairwiseNoncollinearPoints Q P)
      (hB : ∀ S, f S = if B S ∨ meetsPointFamily P S then 1 else 0) :
      IsPairwiseNoncollinearPoints Q (insert p P) ∧
        ∀ S, f S + GrassmannGraph.pointIndicator p S.1 =
          if B S ∨ meetsPointFamily (insert p P) S then 1 else 0 := by
    constructor
    · apply hP.insert_of_not_perp p hp
      intro q hq
      refine disjoint_point_fibre_not_perp_of_support hV hQ hk hkn.le f p q hp (hP.1 q hq)
        hzero (fun S hqS => ?_)
      simp [hB, show meetsPointFamily P S from ⟨q, hq, hqS⟩]
    · intro S
      rw [indicator_add_point p (fun S => B S ∨ meetsPointFamily P S) hB hzero S]
      simp only [meetsPointFamily_insert, or_assoc]
  have hhyper (H : LinFlat (ZMod 2) V (2 * n - 1)) (P : Finset (LinFlat (ZMod 2) V 1))
      (hP : IsPairwiseNoncollinearPoints Q P) (hPH : ∀ q ∈ P, ¬q.carrier ≤ H.carrier)
      (hH : ∀ S, f S = if S.1.carrier ≤ H.carrier ∨ meetsPointFamily P S then 1 else 0) :
      IsPolarTrivialForm Q n k (fun S => f S + GrassmannGraph.pointIndicator p S.1) := by
    obtain ⟨hnew, hnewF⟩ := hadd (fun S => S.1.carrier ≤ H.carrier) P hP hH
    have hpH := point_outside_hyperplane_of_zero_on_fibre hV hQ (by omega) hkn f p hp H
      hzero (fun S hSH => by simp [hH, hSH])
    have hsep : ∀ q ∈ insert p P, ¬q.carrier ≤ H.carrier := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpH
      · exact hPH q hq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨H, insert p P, hnew, hsep, hnewF⟩)))
  rcases hf with hconst | ⟨H, hH⟩ | ⟨P, hP, hF⟩ | ⟨H, P, hP, hPH, hF⟩ | ⟨q, P, hqP, hP, hF⟩
  · obtain ⟨S, hpS⟩ := exists_isotropic_flat_through_point hV Q hQ p hp (by omega) hkn.le
    linarith [hconst S, hzero S hpS]
  · apply hhyper H ∅
    · simp [IsPairwiseNoncollinearPoints]
    · simp
    · intro S
      by_cases hSH : S.1.carrier ≤ H.carrier <;>
        simpa [GrassmannGraph.hyperplaneIndicator, meetsPointFamily, toLinFlat, hSH] using hH S
  · have hEq : ∀ S, f S = if False ∨ meetsPointFamily P S then 1 else 0 := by
      simpa only [false_or] using hF
    obtain ⟨hnew, hnewF⟩ := hadd (fun _ => False) P hP hEq
    exact Or.inr (Or.inr (Or.inl ⟨insert p P, hnew, by simpa only [false_or] using hnewF⟩))
  · exact hhyper H P hP hPH hF
  · let H := pointPerpendicularFlat hV Q hQ q
    have hq : IsIsotropicSubmodule Q q.carrier := hP.1 q (Finset.mem_insert_self _ _)
    have hP' : IsPairwiseNoncollinearPoints Q P := hP.mono (fun _ h => Finset.mem_insert_of_mem h)
    have hF' (S : IsotropicSpace Q k) :
        f S = if (S.1.carrier ≤ H.carrier ∧ ¬q.carrier ≤ S.1.carrier) ∨
          meetsPointFamily P S then 1 else 0 := by
      rw [le_pointPerpendicularFlat_iff]
      exact hF S
    by_cases hpq : p = q
    · subst p
      have hPH (r : LinFlat (ZMod 2) V 1) (hr : r ∈ P) : ¬r.carrier ≤ H.carrier := by
        intro hrH
        exact hP.2 r (Finset.mem_insert_of_mem hr) q (Finset.mem_insert_self _ _)
          (fun he => hqP (he ▸ hr)) ((le_pointPerpendicularFlat_iff hV Q hQ q _).mp hrH)
      have hEq (S : IsotropicSpace Q k) :
          f S + GrassmannGraph.pointIndicator q S.1 =
            if S.1.carrier ≤ H.carrier ∨ meetsPointFamily P S then 1 else 0 := by
        rw [indicator_add_point q
          (fun S => (S.1.carrier ≤ H.carrier ∧ ¬q.carrier ≤ S.1.carrier) ∨ meetsPointFamily P S) hF' hzero]
        have hqH (hqS : q.carrier ≤ S.1.carrier) : S.1.carrier ≤ H.carrier :=
          (le_pointPerpendicularFlat_iff hV Q hQ q _).mpr
            (fun x hx y hy => polarBilin_eq_zero_of_isotropic S.2 hx (hqS hy))
        by_cases hqS : q.carrier ≤ S.1.carrier <;> simp [hqS, hqH]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨H, P, hP', hPH, hEq⟩)))
    · have hpH : ¬p.carrier ≤ H.carrier := by
        intro hpH
        obtain ⟨S, hpS, hSH, hSq⟩ := exists_isotropic_flat_in_perpendicular_avoiding_anchor
          hV Q hQ p q hp hq hpq (by omega) hkn hpH
        change S.1.carrier ≤ H.carrier at hSH
        have h1 : f S = 1 := by simp [hF', hSH, hSq]
        linarith [h1, hzero S hpS]
      have hdisj (r : LinFlat (ZMod 2) V 1) (hr : r ∈ insert q P) : ¬PolarPerp Q p r := by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact fun h => hpH ((le_pointPerpendicularFlat_iff hV Q hQ r _).mpr h)
        · refine disjoint_point_fibre_not_perp_of_support hV hQ hk hkn.le f p r hp (hP'.1 r hr)
            hzero (fun S hrS => ?_)
          simp [hF', show meetsPointFamily P S from ⟨r, hr, hrS⟩]
      have hnew : IsPairwiseNoncollinearPoints Q (insert q (insert p P)) := by
        simpa only [Finset.insert_comm q p] using hP.insert_of_not_perp p hp hdisj
      have hnq : q ∉ insert p P := by simp [Ne.symm hpq, hqP]
      have hEq (S : IsotropicSpace Q k) :
          f S + GrassmannGraph.pointIndicator p S.1 =
            if (S.1.carrier ≤ H.carrier ∧ ¬q.carrier ≤ S.1.carrier) ∨
              meetsPointFamily (insert p P) S then 1 else 0 := by
        rw [indicator_add_point p
          (fun S => (S.1.carrier ≤ H.carrier ∧ ¬q.carrier ≤ S.1.carrier) ∨ meetsPointFamily P S) hF' hzero]
        simp only [meetsPointFamily_insert, or_assoc]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, insert p P, hnq, hnew, fun S => ?_⟩)))
      simpa only [H, le_pointPerpendicularFlat_iff] using hEq S

attribute [-instance] Fintype.decidableForallFintype in
/-- Removing a point fibre contained in a positive form preserves the
classification up to complement. -/
theorem isPolarTrivialForm_or_compl_sub_point
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : k < n) (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (hone : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 1)
    (hf : IsPolarTrivialForm Q n k f) :
    IsPolarTrivialForm Q n k (fun S => f S - GrassmannGraph.pointIndicator p S.1) ∨
      IsPolarTrivialForm Q n k (fun S => 1 - (f S - GrassmannGraph.pointIndicator p S.1)) := by
  have hnoMeeting (P : Finset (LinFlat (ZMod 2) V 1))
      (hP : IsPairwiseNoncollinearPoints Q P) (hpP : p ∈ P)
      (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) :
      ¬meetsPointFamily (P.erase p) S := by
    rintro ⟨q, hq, hqS⟩
    obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
    exact hP.2 q hqP p hpP hne (fun x hx y hy =>
      polarBilin_eq_zero_of_isotropic S.2 (hqS hx) (hpS hy))
  have hcovered (B : IsotropicSpace Q k → Prop) [DecidablePred B]
      (hB : ∀ S, f S = if B S then 1 else 0)
      (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) : B S := by
    by_contra hnot
    have he := hone S hpS
    rw [hB S, ite_eq_right hnot] at he
    norm_num at he
  have herase (B : IsotropicSpace Q k → Prop) [DecidablePred B]
      (P : Finset (LinFlat (ZMod 2) V 1))
      (hP : IsPairwiseNoncollinearPoints Q P) (hpP : p ∈ P)
      (hB : ∀ S, f S = if B S ∨ meetsPointFamily P S then 1 else 0)
      (hBp : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → ¬B S)
      (S : IsotropicSpace Q k) :
      f S - GrassmannGraph.pointIndicator p S.1 =
        if B S ∨ meetsPointFamily (P.erase p) S then 1 else 0 := by
    rw [indicator_sub_point p (fun S => B S ∨ meetsPointFamily P S) hB hone S]
    by_cases hpS : p.carrier ≤ S.1.carrier
    · simp [hpS, hBp S hpS, hnoMeeting P hP hpP S hpS]
    · have he : meetsPointFamily P S ↔ meetsPointFamily (P.erase p) S := by
        constructor
        · rintro ⟨q, hqP, hqS⟩
          exact ⟨q, Finset.mem_erase.mpr ⟨fun he => hpS (he ▸ hqS), hqP⟩, hqS⟩
        · rintro ⟨q, hqP, hqS⟩
          exact ⟨q, (Finset.mem_erase.mp hqP).2, hqS⟩
      simp only [hpS, not_false_eq_true, and_true, he]
  have hhyper (H : LinFlat (ZMod 2) V (2 * n - 1)) (P : Finset (LinFlat (ZMod 2) V 1))
      (hP : IsPairwiseNoncollinearPoints Q P) (hPH : ∀ q ∈ P, ¬q.carrier ≤ H.carrier)
      (hH : ∀ S, f S = if S.1.carrier ≤ H.carrier ∨ meetsPointFamily P S then 1 else 0) :
      IsPolarTrivialForm Q n k (fun S => f S - GrassmannGraph.pointIndicator p S.1) := by
    rcases point_mem_family_or_eq_perpendicular_of_cover hV Q hQ p hp hk hkn H P hP
      (hcovered (fun S => S.1.carrier ≤ H.carrier ∨ meetsPointFamily P S) hH) with hpP | heq
    · have hP' : IsPairwiseNoncollinearPoints Q (P.erase p) :=
        hP.mono (fun _ h => (Finset.mem_erase.mp h).2)
      have hPH' (q : LinFlat (ZMod 2) V 1) (hq : q ∈ P.erase p) : ¬q.carrier ≤ H.carrier :=
        hPH q (Finset.mem_erase.mp hq).2
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨H, P.erase p, hP', hPH', ?_⟩)))
      exact herase (fun S => S.1.carrier ≤ H.carrier) P hP hpP hH
        (fun _ hpS hSH => hPH p hpP (hpS.trans hSH))
    · subst H
      have hnp : p ∉ P := by
        intro hpP
        exact hPH p hpP ((le_pointPerpendicularFlat_iff hV Q hQ p _).mpr
          (fun x hx y hy => polarBilin_eq_zero_of_isotropic hp hx hy))
      have hnew : IsPairwiseNoncollinearPoints Q (insert p P) := by
        apply hP.insert_of_not_perp p hp
        intro q hq hpq
        exact hPH q hq ((le_pointPerpendicularFlat_iff hV Q hQ p _).mpr
          ((polarPerp_comm p q).mp hpq))
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, P, hnp, hnew, fun S => ?_⟩)))
      change f S - GrassmannGraph.pointIndicator p S.1 = _
      rw [indicator_sub_point p
        (fun S => S.1.carrier ≤ (pointPerpendicularFlat hV Q hQ p).carrier ∨ meetsPointFamily P S)
        hH hone S]
      by_cases hpS : p.carrier ≤ S.1.carrier
      · have hmiss : ¬meetsPointFamily P S := by
          rintro ⟨q, hq, hqS⟩
          exact hPH q hq ((le_pointPerpendicularFlat_iff hV Q hQ p _).mpr
            (fun x hx y hy => polarBilin_eq_zero_of_isotropic S.2 (hqS hx) (hpS hy)))
        simp [hpS, hmiss]
      · simp only [le_pointPerpendicularFlat_iff, hpS, not_false_eq_true, and_true]
  rcases hf with hconst | ⟨H, hH⟩ | ⟨P, hP, hF⟩ | ⟨H, P, hP, hPH, hF⟩ | ⟨q, P, hqP, hP, hF⟩
  · right
    refine Or.inr (Or.inr (Or.inl ⟨{p}, ?_, fun S => ?_⟩))
    · simp [IsPairwiseNoncollinearPoints, hp]
    · simp [hconst, GrassmannGraph.pointIndicator]
  · left
    apply hhyper H ∅
    · simp [IsPairwiseNoncollinearPoints]
    · simp
    · intro S
      by_cases hSH : S.1.carrier ≤ H.carrier <;>
        simpa [GrassmannGraph.hyperplaneIndicator, meetsPointFamily, toLinFlat, hSH] using hH S
  · left
    have hpP := point_mem_family_of_fibre_cover hV Q hQ p hp hk hkn P hP
      (hcovered (meetsPointFamily P) hF)
    have hP' : IsPairwiseNoncollinearPoints Q (P.erase p) :=
      hP.mono (fun _ h => (Finset.mem_erase.mp h).2)
    have hF' : ∀ S, f S = if False ∨ meetsPointFamily P S then 1 else 0 := by
      simpa only [false_or] using hF
    refine Or.inr (Or.inr (Or.inl ⟨P.erase p, hP', ?_⟩))
    simpa only [false_or] using herase (fun _ => False) P hP hpP hF' (by simp)
  · exact Or.inl (hhyper H P hP hPH hF)
  · left
    let H := pointPerpendicularFlat hV Q hQ q
    let B (S : IsotropicSpace Q k) := S.1.carrier ≤ H.carrier ∧ ¬q.carrier ≤ S.1.carrier
    have hq : IsIsotropicSubmodule Q q.carrier := hP.1 q (Finset.mem_insert_self _ _)
    have hP' : IsPairwiseNoncollinearPoints Q P := hP.mono (fun _ h => Finset.mem_insert_of_mem h)
    have hF' (S : IsotropicSpace Q k) : f S = if B S ∨ meetsPointFamily P S then 1 else 0 := by
      simpa only [B, H, le_pointPerpendicularFlat_iff] using hF S
    have hpP : p ∈ P := by
      have hcover (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) :
          S.1.carrier ≤ H.carrier ∨ meetsPointFamily P S := by
        rcases hcovered (fun S => B S ∨ meetsPointFamily P S) hF' S hpS with h | h
        · exact Or.inl h.1
        · exact Or.inr h
      rcases point_mem_family_or_eq_perpendicular_of_cover hV Q hQ p hp hk hkn H P hP' hcover
        with hpP | heq
      · exact hpP
      · have hpq : q = p := pointPerpendicularFlat_injective hV Q hQ heq
        subst p
        obtain ⟨S, hqS⟩ := exists_isotropic_flat_through_point hV Q hQ q hq (by omega) hkn.le
        rcases hcovered (fun S => B S ∨ meetsPointFamily P S) hF' S hqS with h | ⟨r, hrP, hrS⟩
        · exact (h.2 hqS).elim
        · exact (hP.2 q (Finset.mem_insert_self _ _) r (Finset.mem_insert_of_mem hrP)
            (fun he => hqP (he.symm ▸ hrP)) (fun x hx y hy =>
              polarBilin_eq_zero_of_isotropic S.2 (hqS hx) (hrS hy))).elim
    have hsep (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) : ¬B S := by
      intro hB
      exact hP.2 p (Finset.mem_insert_of_mem hpP) q (Finset.mem_insert_self _ _)
        (fun he => hqP (he ▸ hpP)) ((le_pointPerpendicularFlat_iff hV Q hQ q _).mp (hpS.trans hB.1))
    have hsub : insert q (P.erase p) ⊆ insert q P := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp hr).2
    have hqP' : q ∉ P.erase p := fun h => hqP (Finset.mem_erase.mp h).2
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, P.erase p, hqP', hP.mono hsub, fun S => ?_⟩)))
    simpa only [B, H, le_pointPerpendicularFlat_iff] using herase B P hP' hpP hF' hsep S

/-- Adding a point indicator on a zero fibre preserves the classification
in either orientation. -/
theorem isPolarTrivialForm_or_compl_add_point
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : k < n) (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (hzero : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 0)
    (hf : IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S)) :
    IsPolarTrivialForm Q n k (fun S => f S + GrassmannGraph.pointIndicator p S.1) ∨
      IsPolarTrivialForm Q n k (fun S => 1 - (f S + GrassmannGraph.pointIndicator p S.1)) := by
  rcases hf with h | h
  · exact Or.inl (isPolarTrivialForm_add_point hV hQ hk hkn f p hp hzero h)
  · have h' := isPolarTrivialForm_or_compl_sub_point hV hQ hk hkn (fun S => 1 - f S) p hp
      (fun S hpS => by simp [hzero S hpS]) h
    have hfun :
        (fun S : IsotropicSpace Q k => (1 - f S) - GrassmannGraph.pointIndicator p S.1) =
          (fun S => 1 - (f S + GrassmannGraph.pointIndicator p S.1)) := by
      funext S
      ring
    have hfun' :
        (fun S : IsotropicSpace Q k => 1 - ((1 - f S) - GrassmannGraph.pointIndicator p S.1)) =
          (fun S => f S + GrassmannGraph.pointIndicator p S.1) := by
      funext S
      ring
    rcases h' with h₁ | h₂
    · exact Or.inr (hfun ▸ h₁)
    · exact Or.inl (hfun' ▸ h₂)

/-- Subtracting a point indicator on a one fibre preserves the
classification in either orientation. -/
theorem isPolarTrivialForm_or_compl_remove_point
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : k < n) (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier)
    (hone : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → f S = 1)
    (hf : IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S)) :
    IsPolarTrivialForm Q n k (fun S => f S - GrassmannGraph.pointIndicator p S.1) ∨
      IsPolarTrivialForm Q n k (fun S => 1 - (f S - GrassmannGraph.pointIndicator p S.1)) := by
  have h' := isPolarTrivialForm_or_compl_add_point hV hQ hk hkn (fun S => 1 - f S) p hp
    (fun S hpS => by simp [hone S hpS]) (by simpa only [sub_sub_cancel] using hf.symm)
  have hfun :
      (fun S : IsotropicSpace Q k => (1 - f S) + GrassmannGraph.pointIndicator p S.1) =
        (fun S => 1 - (f S - GrassmannGraph.pointIndicator p S.1)) := by
    funext S
    ring
  have hfun' :
      (fun S : IsotropicSpace Q k => 1 - ((1 - f S) + GrassmannGraph.pointIndicator p S.1)) =
        (fun S => f S - GrassmannGraph.pointIndicator p S.1) := by
    funext S
    ring
  rcases h' with h₁ | h₂
  · exact Or.inr (hfun ▸ h₁)
  · exact Or.inl (hfun' ▸ h₂)

end

end Grassmann.DegreeOne.Polar
