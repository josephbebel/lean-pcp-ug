import PCP.BGHSV05.EccStar.Program.Rank.FrontierArithmetic

/-! Frontier certificates for the finite affine envelope count. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open scoped BigOperators

abbrev AffineLineFamily (σ : Type) := ℤ × (σ → ℤ)

def affineLineFamilyAt {σ : Type} (l : AffineLineFamily σ) (p : σ) : AffineLine :=
  (l.1, l.2 p)

def affineLineFamilyNeg {σ : Type} (l : AffineLineFamily σ) : AffineLineFamily σ :=
  (-l.1, fun p => -l.2 p)

def affineMaximumRowFamily {σ : Type} (l chosen : AffineLineFamily σ)
    (earlier : Bool) : AffineLineFamily σ :=
  (l.1 - chosen.1, fun p => chosen.2 p - l.2 p - if earlier then 1 else 0)

def affineEnvelopeRowsFamily {σ : Type} {n k : ℕ} (lower : Fin (n + 1) → AffineLineFamily σ)
    (upper : Fin (k + 1) → AffineLineFamily σ) (i : Fin (n + 1)) (j : Fin (k + 1)) :
    List (AffineLineFamily σ) :=
  (List.ofFn fun a => affineMaximumRowFamily (lower a) (lower i) (decide (a < i))) ++
    (List.ofFn fun b => affineMaximumRowFamily (affineLineFamilyNeg (upper b))
      (affineLineFamilyNeg (upper j)) (decide (b < j))) ++
    [affineMaximumRowFamily (lower i) (upper j) false]

theorem affineEnvelopeRowsFamily_eq {σ : Type} {n k : ℕ}
    (lower : Fin (n + 1) → AffineLineFamily σ)
    (upper : Fin (k + 1) → AffineLineFamily σ) (i : Fin (n + 1)) (j : Fin (k + 1)) (p : σ) :
    ((affineEnvelopeRowsFamily lower upper i j).map fun r => (0, r.1, r.2 p)) =
      affineEnvelopeRows (fun a => affineLineFamilyAt (lower a) p)
        (fun b => affineLineFamilyAt (upper b) p) i j := by
  simp only [affineEnvelopeRowsFamily, List.map_append, List.map_ofFn]
  rfl

theorem signedPoly_affineEnvelopeRowsFamily {σ : Type} {e : σ ↪ List Bool} {n k : ℕ}
    (lower : Fin (n + 1) → AffineLineFamily σ)
    (upper : Fin (k + 1) → AffineLineFamily σ) (i : Fin (n + 1)) (j : Fin (k + 1))
    (hl : ∀ a, SignedPoly e (lower a).2) (hu : ∀ b, SignedPoly e (upper b).2) :
    ∀ r ∈ affineEnvelopeRowsFamily lower upper i j, SignedPoly e r.2 := by
  have hrow (l c : AffineLineFamily σ) (b : Bool) (h₁ : SignedPoly e l.2)
      (h₂ : SignedPoly e c.2) : SignedPoly e (affineMaximumRowFamily l c b).2 :=
    (h₂.sub h₁).sub (SignedPoly.const (if b then 1 else 0))
  have hneg (l : AffineLineFamily σ) (h : SignedPoly e l.2) :
      SignedPoly e (affineLineFamilyNeg l).2 :=
    ((SignedPoly.const 0).sub h).of_eq fun p => zero_sub (l.2 p)
  intro r hr
  simp only [affineEnvelopeRowsFamily, List.mem_append, List.mem_ofFn, List.mem_singleton] at hr
  rcases hr with (⟨a, rfl⟩ | ⟨b, rfl⟩) | rfl
  · exact hrow _ _ _ (hl a) (hl i)
  · exact hrow _ _ _ (hneg _ (hu b)) (hneg _ (hu j))
  · exact hrow _ _ _ (hl i) (hu j)

theorem signedPoly_affineEnvelopePairCount {σ : Type} {e : σ ↪ List Bool} {n k : ℕ}
    (lower : Fin (n + 1) → AffineLineFamily σ)
    (upper : Fin (k + 1) → AffineLineFamily σ) (i : Fin (n + 1)) (j : Fin (k + 1))
    (rows : List (AffineLineFamily σ)) (lo hi : σ → ℤ)
    (hl : ∀ a, SignedPoly e (lower a).2) (hu : ∀ b, SignedPoly e (upper b).2)
    (hr : ∀ r ∈ rows, SignedPoly e r.2) (hlo : SignedPoly e lo) (hhi : SignedPoly e hi) :
    SignedPoly e (fun p => affineEnvelopePairCount (fun a => affineLineFamilyAt (lower a) p)
      (fun b => affineLineFamilyAt (upper b) p) i j (rows.map fun r => (0, r.1, r.2 p)) (lo p, hi p)) := by
  let allRows := affineEnvelopeRowsFamily lower upper i j ++ rows
  have hrows : ∀ r ∈ allRows, SignedPoly e r.2 := by
    intro r hr'
    rcases List.mem_append.mp hr' with hleft | hright
    · exact signedPoly_affineEnvelopeRowsFamily lower upper i j hl hu r hleft
    · exact hr r hright
  have hs := SignedPoly.slice allRows hlo hhi hrows
  let intercept := fun p => (upper j).2 p - (lower i).2 p + 1
  have hc : SignedPoly e intercept := ((hu j).sub (hl i)).add (SignedPoly.const 1)
  refine (SignedPoly.affinePair ((upper j).1 - (lower i).1) hs.1 hs.2 hc).of_eq fun p => ?_
  have hrEq : (allRows.map fun r => (0, r.1, r.2 p)) =
      affineEnvelopeRows (fun a => affineLineFamilyAt (lower a) p)
        (fun b => affineLineFamilyAt (upper b) p) i j ++ (rows.map fun r => (0, r.1, r.2 p)) := by
    dsimp only [allRows]
    rw [List.map_append, affineEnvelopeRowsFamily_eq]
  simp only [affineEnvelopePairCount, affineLineFamilyAt, intercept, hrEq]

end PCP.BGHSV05
