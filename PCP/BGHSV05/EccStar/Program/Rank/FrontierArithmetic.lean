import PCP.BGHSV05.EccStar.Program.Rank.FrontierSlice

/-! Composition of the signed arithmetic used by a fixed affine region count. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open scoped BigOperators

/-- A native binary computation of an integer-valued function, using a signed pair
whose difference is the specified value. -/
def SignedPoly {σ : Type} (e : σ ↪ List Bool) (f : σ → ℤ) : Prop :=
  ∃ g : σ → SignedNat, ComputableInPolyTime g e signedNatEncoding ∧
    ∀ p, signedNatValue (g p) = f p

namespace SignedPoly

variable {σ : Type} {e : σ ↪ List Bool} {f g : σ → ℤ}

theorem of_eq (h : SignedPoly e f) (heq : ∀ p, f p = g p) : SignedPoly e g := by
  obtain ⟨out, hpoly, hout⟩ := h
  exact ⟨out, hpoly, fun p => (hout p).trans (heq p)⟩

theorem of_nat {f : σ → ℕ} (h : ComputableInPolyTime f e encNat) :
    SignedPoly e (fun p => (f p : ℤ)) :=
  ⟨fun p => (f p, 0), h.prod (ComputableInPolyTime.const 0), fun p => by simp [signedNatValue]⟩

theorem const (k : ℤ) : SignedPoly e (fun _ => k) := by
  refine ⟨fun _ => (k.toNat, (-k).toNat), ComputableInPolyTime.const _, fun _ => ?_⟩
  cases k with
  | ofNat n => simp [signedNatValue]
  | negSucc n =>
    change 0 - ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ)
    exact zero_sub _

theorem add (hf : SignedPoly e f) (hg : SignedPoly e g) :
    SignedPoly e (fun p => f p + g p) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨fun p => signedNatAdd (u p, v p), computableInPolyTime_signedNatAdd.comp (hu.prod hv), fun p => ?_⟩
  rw [signedNatValue_add, huf, hvg]

theorem sub (hf : SignedPoly e f) (hg : SignedPoly e g) :
    SignedPoly e (fun p => f p - g p) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨fun p => signedNatSub (u p, v p), computableInPolyTime_signedNatSub.comp (hu.prod hv), fun p => ?_⟩
  rw [signedNatValue_sub, huf, hvg]

theorem mul (hf : SignedPoly e f) (hg : SignedPoly e g) :
    SignedPoly e (fun p => f p * g p) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨fun p => signedNatMul (u p, v p), computableInPolyTime_signedNatMul.comp (hu.prod hv), fun p => ?_⟩
  rw [signedNatValue_mul, huf, hvg]

theorem div (hf : SignedPoly e f) (d : ℤ) (hd : 0 < d) :
    SignedPoly e (fun p => f p / d) := by
  obtain ⟨u, hu, huf⟩ := hf
  refine ⟨fun p => signedNatDiv d.toNat (u p), (computableInPolyTime_signedNatDiv d.toNat).comp hu,
    fun p => ?_⟩
  rw [signedNatValue_div (by omega), huf, Int.toNat_of_nonneg hd.le]

theorem min (hf : SignedPoly e f) (hg : SignedPoly e g) :
    SignedPoly e (fun p => min (f p) (g p)) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨fun p => signedNatMin (u p, v p), computableInPolyTime_signedNatMin.comp (hu.prod hv), fun p => ?_⟩
  rw [signedNatValue_min, huf, hvg]

theorem max (hf : SignedPoly e f) (hg : SignedPoly e g) :
    SignedPoly e (fun p => max (f p) (g p)) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨fun p => signedNatMax (u p, v p), computableInPolyTime_signedNatMax.comp (hu.prod hv), fun p => ?_⟩
  rw [signedNatValue_max, huf, hvg]

theorem toNat (hf : SignedPoly e f) : ComputableInPolyTime (fun p => (f p).toNat) e encNat := by
  obtain ⟨u, hu, huf⟩ := hf
  refine (computableInPolyTime_signedNatToNat.comp hu).of_enc_eq fun p => ?_
  rw [Function.comp_apply, signedNatToNat_eq, huf]

theorem ite_lt (hf : SignedPoly e f) (hg : SignedPoly e g) {u v : σ → ℤ}
    (hu : SignedPoly e u) (hv : SignedPoly e v) :
    SignedPoly e (fun p => if f p < g p then u p else v p) := by
  obtain ⟨f', hf', hhf⟩ := hf
  obtain ⟨g', hg', hhg⟩ := hg
  obtain ⟨u', hu', hhu⟩ := hu
  obtain ⟨v', hv', hhv⟩ := hv
  let cmp := fun p => signedNatLt (f' p, g' p)
  have hc : ComputableInPolyTime cmp e encBool :=
    computableInPolyTime_signedNatLt.comp (hf'.prod hg')
  refine ⟨fun p => if cmp p then u' p else v' p, hc.ite hu' hv', fun p => ?_⟩
  have hcmp : cmp p = true ↔ f p < g p := by
    change signedNatLt (f' p, g' p) = true ↔ f p < g p
    rw [signedNatLt_eq_true, hhf, hhg]
  change signedNatValue (if cmp p = true then u' p else v' p) =
    if f p < g p then u p else v p
  by_cases h : f p < g p
  · rw [ite_eq_left (hcmp.mpr h), ite_eq_left h, hhu]
  · have hn : ¬ cmp p = true := h ∘ hcmp.mp
    rw [ite_eq_right hn, ite_eq_right h, hhv]

theorem sum {ι : Type} (s : Finset ι) (f : ι → σ → ℤ)
    (hf : ∀ i ∈ s, SignedPoly e (f i)) : SignedPoly e (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).of_eq fun p => by simp
  | insert i s hi ih =>
    have h₁ := hf i (Finset.mem_insert_self ..)
    have h₂ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact (h₁.add h₂).of_eq fun p => by rw [Finset.sum_insert hi]

theorem slice (rows : List (ℤ × (σ → ℤ))) {lo hi : σ → ℤ}
    (hl : SignedPoly e lo) (hh : SignedPoly e hi)
    (hr : ∀ r ∈ rows, SignedPoly e r.2) :
    let bounds := fun p => affineSlice (rows.map fun r => (0, r.1, r.2 p)) 0 (lo p, hi p)
    SignedPoly e (fun p => (bounds p).1) ∧ SignedPoly e (fun p => (bounds p).2) := by
  induction rows generalizing lo hi with
  | nil => exact ⟨hl, hh⟩
  | cons r rows ih =>
    let update := fun p : σ => restrictAffineSlice 0 (lo p, hi p) (0, r.1, r.2 p)
    have h₀ := hr r (List.mem_cons_self ..)
    have hupdate : SignedPoly e (fun p => (update p).1) ∧
        SignedPoly e (fun p => (update p).2) := by
      by_cases hp : 0 < r.1
      · exact ⟨hl.of_eq (fun p => by simp [update, restrictAffineSlice, hp]),
          (hh.min (h₀.div r.1 hp)).of_eq (fun p => by simp [update, restrictAffineSlice, hp])⟩
      · by_cases hn : r.1 < 0
        · have hd := h₀.div (-r.1) (by omega)
          have hneg := (SignedPoly.const (e := e) 0).sub hd
          exact ⟨(hl.max hneg).of_eq (fun p => by simp [update, restrictAffineSlice, hp, hn]),
            hh.of_eq (fun p => by simp [update, restrictAffineSlice, hp, hn])⟩
        · refine ⟨(h₀.ite_lt (const 0) (const 1) hl).of_eq ?_,
            (h₀.ite_lt (const 0) (const 0) hh).of_eq ?_⟩
          all_goals
            intro p
            by_cases h : r.2 p < 0
            · simp [update, restrictAffineSlice, hp, hn, h, not_le_of_gt h]
            · simp [update, restrictAffineSlice, hp, hn, h, not_lt.mp h]
    exact ih hupdate.1 hupdate.2 (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))

theorem affinePair (slope : ℤ) {lo hi intercept : σ → ℤ}
    (hol : SignedPoly e lo) (hoh : SignedPoly e hi) (hc : SignedPoly e intercept) :
    SignedPoly e (fun p => (((hi p + 1 - lo p).toNat : ℕ) : ℤ) *
      (slope * (lo p + hi p) + 2 * intercept p)) :=
  (SignedPoly.of_nat ((hoh.add (const 1)).sub hol).toNat).mul
    (((const slope).mul (hol.add hoh)).add ((const 2).mul hc))

end SignedPoly

end PCP.BGHSV05
