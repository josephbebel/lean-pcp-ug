import Boolean.Polynomial.Permute
import Slice.Harmonic.Dunkl.LastTwoCoeff
import Slice.Harmonic.Polynomial.PermuteRestrict
import Slice.Harmonic.Dunkl.UniquenessPropagation
open Slice.MultilinearPoly
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Uniqueness of harmonic extensions by transposition induction

The injectivity statement behind uniqueness of harmonic extensions: a harmonic multilinear
polynomial of degree at most `min r (n-r)` that vanishes on `Slice n r` is zero
(`FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe`). The proof is by induction on
the degree. For a transposition `(i j)`, permute `(i, j)` to the last two coordinates
(`sendPairToLastTwo`); the polynomial `bcLastTwo`, whose coefficient at `S` is
`c_{S ∪ {last}} - c_{S ∪ {secondLast}}`, is harmonic of lower degree and vanishes on a smaller
slice, so it is zero by induction. Hence `p` is invariant under all transpositions, and a
symmetric harmonic polynomial vanishing on the slice is zero.

Reference: Filmus and Mossel, *Harmonicity and invariance on slices of the Boolean cube*.
-/

namespace FilmusUniqueness
open Boolean

open scoped BigOperators
open Boolean.MultilinearPoly

lemma swap_conj {N : ℕ} [DecidableEq (Fin N)]
    (σ : Equiv.Perm (Fin N)) (a b : Fin N) :
    σ⁻¹ * Equiv.swap a b * σ = Equiv.swap ((σ⁻¹) a) ((σ⁻¹) b) := by
  ext x
  by_cases hx1 : x = (σ⁻¹) a
  · subst hx1
    simp [Equiv.Perm.mul_apply]
  by_cases hx2 : x = (σ⁻¹) b
  · subst hx2
    simp [Equiv.Perm.mul_apply]
  have hxa : σ x ≠ a := by
    intro h
    apply hx1
    have := congrArg (fun y => (σ⁻¹) y) h
    simpa using this
  have hxb : σ x ≠ b := by
    intro h
    apply hx2
    have := congrArg (fun y => (σ⁻¹) y) h
    simpa using this
  have hxfix : Equiv.swap ((σ⁻¹) a) ((σ⁻¹) b) x = x := by
    simpa using (Equiv.swap_apply_of_ne_of_ne hx1 hx2)
  have hxfix' : Equiv.swap (σ.symm a) (σ.symm b) x = x := by
    simpa using hxfix
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb, hxfix']

/-- An explicit permutation of `Fin (n+2)` sending a given ordered pair `(i, j)` of distinct indices
to `(secondLast, last)`, built from at most two transpositions. -/
def sendPairToLastTwo (n : ℕ) (i j : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  if _ : i = secondLast n then
    if _ : j = last n then 1 else Equiv.swap (last n) j
  else if _ : i = last n then
    if _ : j = secondLast n then Equiv.swap (secondLast n) (last n)
    else (Equiv.swap (last n) j) * (Equiv.swap (secondLast n) (last n))
  else if _ : j = last n then
    Equiv.swap (secondLast n) i
  else if _ : j = secondLast n then
    (Equiv.swap (secondLast n) i) * (Equiv.swap (secondLast n) (last n))
  else
    (Equiv.swap (last n) j) * (Equiv.swap (secondLast n) i)

lemma swap_last_fix_secondLast {n : ℕ} [DecidableEq (Fin (n + 2))] (j : Fin (n + 2))
    (hjS : j ≠ secondLast n) :
    (Equiv.swap (last n) j) (secondLast n) = secondLast n := by
  have hne1 : secondLast n ≠ last n := secondLast_ne_last n
  have hne2 : secondLast n ≠ j := ne_comm.1 hjS
  simpa using
    (Equiv.swap_apply_of_ne_of_ne (a := last n) (b := j) (x := secondLast n) hne1 hne2)

lemma swap_secondLast_fix_last {n : ℕ} [DecidableEq (Fin (n + 2))] (i : Fin (n + 2))
    (hiL : i ≠ last n) :
    (Equiv.swap (secondLast n) i) (last n) = last n := by
  have hne1 : last n ≠ secondLast n := (secondLast_ne_last n).symm
  have hne2 : last n ≠ i := by simpa using hiL.symm
  simpa using
    (Equiv.swap_apply_of_ne_of_ne (a := secondLast n) (b := i) (x := last n) hne1 hne2)

lemma sendPairToLastTwo_apply_left {n : ℕ} [DecidableEq (Fin (n + 2))]
    (i j : Fin (n + 2)) (hij : i ≠ j) :
    sendPairToLastTwo n i j i = secondLast n := by
  classical
  -- Align `DecidableEq` instances so that `Equiv.swap` terms match after rewriting `sendPairToLastTwo`.
  have hinst : (inferInstance : DecidableEq (Fin (n + 2))) = instDecidableEqFin (n + 2) := by
    exact Subsingleton.elim _ _
  cases hinst
  by_cases hi : i = secondLast n
  · subst hi
    by_cases hj : j = last n
    · subst hj
      simp [sendPairToLastTwo]
    · have hne1 : secondLast n ≠ last n := secondLast_ne_last n
      have hne2 : secondLast n ≠ j := by
        intro h
        apply hij
        simp [h]
      have hs : (Equiv.swap (last n) j) (secondLast n) = secondLast n := by
        simpa using
          (Equiv.swap_apply_of_ne_of_ne (a := last n) (b := j) (x := secondLast n) hne1 hne2)
      simpa [sendPairToLastTwo, hj] using hs
  by_cases hiL : i = last n
  · subst hiL
    by_cases hjS : j = secondLast n
    · subst hjS
      simp [sendPairToLastTwo, hi]
    · -- `j ≠ secondLast`, so we use the two-swap expression.
      have hs : (Equiv.swap (last n) j) (secondLast n) = secondLast n :=
        swap_last_fix_secondLast (n := n) j hjS
      -- `(swap last j * swap secondLast last) last = swap last j (secondLast)`.
      simpa [sendPairToLastTwo, hi, hjS, Equiv.Perm.mul_apply] using hs
  by_cases hjL : j = last n
  · -- `j = last`, so we take `swap secondLast i`.
    subst hjL
    simp [sendPairToLastTwo, hi, hiL, Equiv.swap_apply_right]
  by_cases hjS : j = secondLast n
  · -- `j = secondLast`, so we take `swap secondLast i * swap secondLast last`.
    subst hjS
    have hneS : i ≠ secondLast n := by simpa using hi
    have hneL : i ≠ last n := by simpa using hiL
    have hinner : (Equiv.swap (secondLast n) (last n)) i = i := by
      simpa using (Equiv.swap_apply_of_ne_of_ne (a := secondLast n) (b := last n) (x := i) hneS hneL)
    calc
      sendPairToLastTwo n i (secondLast n) i
          = (Equiv.swap (secondLast n) i) ((Equiv.swap (secondLast n) (last n)) i) := by
              simp [sendPairToLastTwo, hi, hiL, hjL, Equiv.Perm.mul_apply]
      _ = (Equiv.swap (secondLast n) i) i := by simp [hinner]
      _ = secondLast n := by simp [Equiv.swap_apply_right]
  · -- General case: `(swap last j) * (swap secondLast i)`.
    have hs : (Equiv.swap (last n) j) (secondLast n) = secondLast n :=
      swap_last_fix_secondLast (n := n) j hjS
    simpa [sendPairToLastTwo, hi, hiL, hjL, hjS, Equiv.Perm.mul_apply, Equiv.swap_apply_right] using hs

lemma sendPairToLastTwo_apply_right {n : ℕ} [DecidableEq (Fin (n + 2))]
    (i j : Fin (n + 2)) (hij : i ≠ j) :
    sendPairToLastTwo n i j j = last n := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin (n + 2))) = instDecidableEqFin (n + 2) := by
    exact Subsingleton.elim _ _
  cases hinst
  by_cases hi : i = secondLast n
  · subst hi
    by_cases hj : j = last n
    · subst hj
      simp [sendPairToLastTwo]
    · simp [sendPairToLastTwo, hj, Equiv.swap_apply_right]
  by_cases hiL : i = last n
  · subst hiL
    by_cases hjS : j = secondLast n
    · subst hjS
      simp [sendPairToLastTwo, hi, Equiv.swap_apply_left]
    · -- `j ≠ secondLast`, so the outer swap sends `j ↦ last`.
      have hjL : j ≠ last n := by
        intro h
        apply hij
        simp [h]
      have hinner : (Equiv.swap (secondLast n) (last n)) j = j := by
        simp [Equiv.swap_apply_of_ne_of_ne hjS hjL]
      simp [sendPairToLastTwo, hi, hjS, Equiv.Perm.mul_apply, hinner, Equiv.swap_apply_right]
  by_cases hjL : j = last n
  · subst hjL
    have hs : (Equiv.swap (secondLast n) i) (last n) = last n :=
      swap_secondLast_fix_last (n := n) i hiL
    simpa [sendPairToLastTwo, hi, hiL] using hs
  by_cases hjS : j = secondLast n
  · subst hjS
    have hne1 : last n ≠ secondLast n := by
      exact (secondLast_ne_last n).symm
    have hne2 : last n ≠ i := by
      intro h
      apply hiL
      simp [h]
    have houter : (Equiv.swap (secondLast n) i) (last n) = last n := by
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    simp [sendPairToLastTwo, hi, hiL, hjL, Equiv.Perm.mul_apply, Equiv.swap_apply_left, houter]
  · -- General case: inner swap fixes `j`, then outer swap sends `j ↦ last`.
    have hneS : j ≠ secondLast n := hjS
    have hneI : j ≠ i := by
      intro h
      apply hij
      simp [h]
    have hinner : (Equiv.swap (secondLast n) i) j = j := by
      simp [Equiv.swap_apply_of_ne_of_ne hneS hneI]
    simp [sendPairToLastTwo, hi, hiL, hjL, hjS, Equiv.Perm.mul_apply, hinner, Equiv.swap_apply_right]

/-- If a multilinear polynomial `p` is harmonic, has degree at most `d ≤ min(r, n-r)`, and vanishes
on `Slice n r` (with `r ≤ n`), then `p = 0`. -/
lemma restrictSlice_eq_zero_of_harmonic_degreeLe {n r d : ℕ}
    (hrn : r ≤ n) (hd : d ≤ min r (n - r)) (p : MultilinearPoly n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_deg : p.hasDegreeAtMost d)
    (hp_slice : restrictSlice (n := n) (r := r) p = 0) :
    p = 0 := by
  classical
  -- Filmus–Mossel transposition induction, by induction on the degree bound `d`.
  -- Steps for `d+1`:
  -- 1. For any transposition `(i,j)`, conjugate it to the “last-two swap” using `sendPairToLastTwo`.
  -- 2. Apply the `bcLastTwo` reduction: the `B - C` polynomial vanishes on a
  --    smaller slice, and use the induction hypothesis to deduce `bcLastTwo = 0`.
  -- 3. Conclude `p` is invariant under all transpositions.
  -- 4. Invariance + harmonicity imply all nonempty coefficients are `0`, hence `p` is constant.
  -- 5. The slice-vanishing assumption forces the constant to be `0`.
  induction d generalizing n r p with
  | zero =>
      -- `hasDegreeAtMost 0` means all nonempty coefficients vanish.
      have hcoeff0 : ∀ S : Finset (Fin n), S ≠ ∅ → p.coeff S = 0 := by
        intro S hS
        have hpos : 0 < S.card := by
          have : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
          simpa [Finset.card_pos] using this
        exact hp_deg S (by simpa using hpos)
      -- Pick a concrete element of the slice (exists since `r ≤ n`).
      have : Nonempty (Slice n r) := by
        classical
        -- Use the first `r` elements of `Fin n`.
        let base : Finset (Fin n) :=
          (Finset.univ : Finset (Fin r)).image (Fin.castLE hrn)
        have hbase : base.card = r := by
          classical
          simpa [base] using (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin r)))
            (f := Fin.castLE hrn) (Fin.castLE_injective hrn))
        exact ⟨⟨base, hbase⟩⟩
      -- The restriction vanishes at this slice point, so the constant term vanishes.
      have hcoeff_empty : p.coeff (∅ : Finset (Fin n)) = 0 := by
        classical
        let S0 : Slice n r := Classical.choice (inferInstance : Nonempty (Slice n r))
        have h0 : p.eval (indicatorVec S0.1) = 0 := by
          have := congrArg (fun f : Slice n r → ℝ => f S0) hp_slice
          simpa [restrictSlice] using this
        -- Evaluate `p` on an indicator vector: only the empty coefficient survives.
        have hEval : p.eval (indicatorVec S0.1) = p.coeff (∅ : Finset (Fin n)) := by
          classical
          rw [MultilinearPoly.eval_indicatorVec]
          have hempty : (∅ : Finset (Fin n)) ∈ S0.1.powerset := by simp
          -- Split off the empty set from the sum over subsets.
          rw [← Finset.add_sum_erase _ _ hempty]
          have hzero : (∑ U ∈ S0.1.powerset.erase (∅ : Finset (Fin n)), p.coeff U) = 0 := by
            apply Finset.sum_eq_zero
            intro U hU
            have hUne : U ≠ ∅ := (Finset.mem_erase.mp hU).1
            simp [hcoeff0 U hUne]
          simp [hzero]
        linarith
      -- Conclude `p = 0` by coefficientwise ext.
      ext S
      by_cases hS : S = ∅
      · subst hS
        simp [hcoeff_empty]
      · simp [hcoeff0 S hS]
  | succ d ih =>
      -- First show invariance under all transpositions `(i,j)`.
      have hswapAll :
          ∀ i j : Fin n, i ≠ j → MultilinearPoly.permute (Equiv.swap i j) p = p := by
        classical
        cases n with
        | zero =>
            intro i
            exact (Fin.elim0 i)
        | succ n1 =>
            cases n1 with
            | zero =>
                -- `Fin 1` has no distinct pair.
                intro i j hij
                have : i = j := by
                  ext
                  omega
                exact (hij this).elim
            | succ m =>
                intro i j hij
                have : DecidableEq (Fin (m + 2)) := instDecidableEqFin (m + 2)
                have hinst : (inferInstance : DecidableEq (Fin (m + 2))) = instDecidableEqFin (m + 2) := by
                  exact Subsingleton.elim _ _
                cases hinst
                -- Permute so that `(i,j)` becomes the last two coordinates.
                let σ : Equiv.Perm (Fin (m + 2)) := sendPairToLastTwo m i j
                have hσi : σ i = secondLast m := sendPairToLastTwo_apply_left (n := m) i j hij
                have hσj : σ j = last m := sendPairToLastTwo_apply_right (n := m) i j hij
                let q : MultilinearPoly (m + 2) := MultilinearPoly.permute σ p
                have hq_harm : MultilinearPoly.harmonicOp q = 0 := by
                  have hperm : MultilinearPoly.permute σ (MultilinearPoly.harmonicOp p) = 0 := by
                    have hzero : MultilinearPoly.permute σ (0 : MultilinearPoly (m + 2)) = 0 := by
                      ext S
                      simp [MultilinearPoly.permute]
                    simpa [hzero] using congrArg (MultilinearPoly.permute σ) hp_harm
                  simpa [q, harmonicOp_permute] using hperm
                have hq_deg : q.hasDegreeAtMost (d + 1) :=
                  hasDegreeAtMost_permute (σ := σ) (p := p) hp_deg
                have hq_slice : restrictSlice (n := m + 2) (r := r) q = 0 := by
                  simpa [q] using
                    restrictSlice_permute_eq_zero_of_eq_zero (n := m + 2) (r := r) σ p hp_slice
                have hdr : d + 1 ≤ r := le_trans hd (Nat.min_le_left _ _)
                have hdnr : d + 1 ≤ (m + 2 - r) := le_trans hd (Nat.min_le_right _ _)
                have hrpos : 0 < r := lt_of_lt_of_le (Nat.succ_pos d) hdr
                have hrn' : r - 1 ≤ m := by
                  have : 0 < m + 2 - r := lt_of_lt_of_le (Nat.succ_pos d) hdnr
                  have : r < m + 2 := Nat.lt_of_sub_pos this
                  omega
                have hd' : d ≤ min (r - 1) (m - (r - 1)) := by
                  omega
                -- the induction hypothesis, applied to `bcLastTwo m q`
                have hbc_deg : (bcLastTwo m q).hasDegreeAtMost d :=
                  hasDegreeAtMost_bcLastTwo (n := m) (d := d) (p := q) hq_deg
                have hbc_harm : MultilinearPoly.harmonicOp (bcLastTwo m q) = 0 :=
                  harmonicOp_bcLastTwo (n := m) (p := q) hq_harm
                have hbc_slice : restrictSlice (n := m) (r := r - 1) (bcLastTwo m q) = 0 :=
                  restrictSlice_bcLastTwo_eq_zero_of_restrictSlice_eq_zero (n := m) (r := r) hrpos q hq_slice
                have hbc0 : bcLastTwo m q = 0 :=
                  ih (n := m) (r := r - 1) (p := bcLastTwo m q) hrn' hd' hbc_harm hbc_deg hbc_slice
                have hswapLast : MultilinearPoly.permute (Equiv.swap (secondLast m) (last m)) q = q :=
                  permute_swap_last_two_of_bcLastTwo_eq_zero (n := m) (p := q) hbc0
                -- Conjugate back.
                have hconj :
                    MultilinearPoly.permute (σ⁻¹ * (Equiv.swap (secondLast m) (last m)) * σ) p = p := by
                  have := congrArg (MultilinearPoly.permute σ⁻¹) hswapLast
                  simpa [q, MultilinearPoly.permute_mul, MultilinearPoly.permute_inv] using this
                have hσinv_second : (σ⁻¹) (secondLast m) = i := by
                  have := congrArg (fun t => (σ⁻¹) t) hσi
                  simpa using this.symm
                have hσinv_last : (σ⁻¹) (last m) = j := by
                  have := congrArg (fun t => (σ⁻¹) t) hσj
                  simpa using this.symm
                have hswap_conj :
                    σ⁻¹ * Equiv.swap (secondLast m) (last m) * σ = Equiv.swap i j := by
                  calc
                    σ⁻¹ * Equiv.swap (secondLast m) (last m) * σ
                        = Equiv.swap ((σ⁻¹) (secondLast m)) ((σ⁻¹) (last m)) := by
                            simpa using (swap_conj (N := m + 2) σ (secondLast m) (last m))
                    _ = _ := by simp [hσinv_second, hσinv_last]
                simpa [hswap_conj] using hconj
      -- by transposition invariance and harmonicity, every nonempty coefficient is zero
      have hcoeff_nonempty : ∀ S : Finset (Fin n), S ≠ ∅ → p.coeff S = 0 := by
        classical
        -- Claim: for any `T` and any `i ∉ T`, the coefficient of `insert i T` is `0`.
        have hinsert0 : ∀ (T : Finset (Fin n)) (i : Fin n), i ∉ T → p.coeff (insert i T) = 0 := by
          intro T i hiT
          classical
          -- harmonicity at `T`
          have hharmT :
              (∑ j : Fin n, if j ∈ T then 0 else p.coeff (insert j T)) = 0 := by
            have := congrArg (fun q : MultilinearPoly n => q.coeff T) hp_harm
            simpa [MultilinearPoly.harmonicOp_coeff] using this
          -- Restrict the sum to the complement `Tᶜ`.
          have hsum_comp :
              (∑ j : Fin n, if j ∈ T then 0 else p.coeff (insert j T)) =
                (Tᶜ : Finset (Fin n)).sum (fun j => p.coeff (insert j T)) := by
            classical
            let f : Fin n → ℝ := fun j => p.coeff (insert j T)
            let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j => j ∉ T
            have hU : U = (Tᶜ : Finset (Fin n)) := by
              ext j
              simp [U, Finset.mem_compl]
            have hR :
                (Tᶜ : Finset (Fin n)).sum f =
                  ∑ j : Fin n, if j ∈ T then 0 else f j := by
              have hUf :
                  U.sum f = (Finset.univ : Finset (Fin n)).sum (fun j => if j ∉ T then f j else 0) := by
                simpa [U] using
                  (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
                    (p := fun j => j ∉ T) (f := f))
              have hIf :
                  (Finset.univ : Finset (Fin n)).sum (fun j => if j ∉ T then f j else 0) =
                    (Finset.univ : Finset (Fin n)).sum (fun j => if j ∈ T then 0 else f j) := by
                refine Finset.sum_congr rfl ?_
                intro j _
                by_cases hj : j ∈ T <;> simp [hj]
              calc
                (Tᶜ : Finset (Fin n)).sum f = U.sum f := by simp [hU]
                _ = (Finset.univ : Finset (Fin n)).sum (fun j => if j ∉ T then f j else 0) := hUf
                _ = (Finset.univ : Finset (Fin n)).sum (fun j => if j ∈ T then 0 else f j) := hIf
                _ = ∑ j : Fin n, if j ∈ T then 0 else f j := by rfl
            simpa [f] using hR.symm
          -- All summands over `Tᶜ` are equal by transposition-invariance (swap within the complement).
          have hconst : ∀ j ∈ (Tᶜ : Finset (Fin n)), p.coeff (insert j T) = p.coeff (insert i T) := by
            intro j hj
            by_cases hji : j = i
            · subst hji
              simp
            · have hij' : i ≠ j := by simpa [eq_comm] using hji
              have hiT' : i ∈ (Tᶜ : Finset (Fin n)) := by simpa [Finset.mem_compl] using hiT
              have hjT' : j ∉ T := by simpa [Finset.mem_compl] using hj
              -- Apply invariance under `swap i j` to the set `insert i T`.
              have hswap := hswapAll i j hij'
              have hcoeff := congrArg (fun q : MultilinearPoly n => q.coeff (insert i T)) hswap
              have himageT : T.image (Equiv.swap i j) = T := by
                ext x
                constructor
                · intro hx
                  rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
                  have hyi : y ≠ i := by
                    intro h
                    subst h
                    exact hiT hyT
                  have hyj : y ≠ j := by
                    intro h
                    subst h
                    exact hjT' hyT
                  simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hyT
                · intro hx
                  refine Finset.mem_image.mpr ?_
                  refine ⟨x, hx, ?_⟩
                  have hxi : x ≠ i := by
                    intro h
                    subst h
                    exact hiT hx
                  have hxj : x ≠ j := by
                    intro h
                    subst h
                    exact hjT' hx
                  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
              have himage :
                  (insert i T).image (Equiv.swap i j) = insert j T := by
                simp [Finset.image_insert, Equiv.swap_apply_left, himageT]
              have hswap_symm : (Equiv.swap i j).symm = Equiv.swap i j := by
                ext x
                simp
              have : p.coeff (insert j T) = p.coeff (insert i T) := by
                simpa [MultilinearPoly.coeff_permute, hswap_symm, himage, himageT] using hcoeff
              simp [this]
          -- by the harmonicity sum, the common value is `0`
          have hi_mem : i ∈ (Tᶜ : Finset (Fin n)) := by simpa [Finset.mem_compl] using hiT
          have hcard_pos : 0 < (Tᶜ : Finset (Fin n)).card := by
            exact Finset.card_pos.mpr ⟨i, hi_mem⟩
          have hsum :
              (Tᶜ : Finset (Fin n)).sum (fun j => p.coeff (insert j T)) =
                (Tᶜ : Finset (Fin n)).card • p.coeff (insert i T) := by
            classical
            calc
              (Tᶜ : Finset (Fin n)).sum (fun j => p.coeff (insert j T))
                  = (Tᶜ : Finset (Fin n)).sum (fun _j => p.coeff (insert i T)) := by
                      refine Finset.sum_congr rfl ?_
                      intro j hj
                      simp [hconst j hj]
              _ = (Tᶜ : Finset (Fin n)).card • p.coeff (insert i T) := by
                      simp [Finset.sum_const]
          have : ((Tᶜ : Finset (Fin n)).card : ℝ) * p.coeff (insert i T) = 0 := by
            -- `0 = sum = card • c`.
            have h0 : (Tᶜ : Finset (Fin n)).sum (fun j => p.coeff (insert j T)) = 0 := by
              have := congrArg (fun z => z) hharmT
              simpa [hsum_comp] using this
            have h0' : (Tᶜ : Finset (Fin n)).card • p.coeff (insert i T) = 0 := by
              simpa [hsum] using h0
            simpa [nsmul_eq_mul] using h0'
          have hcard_ne : ((Tᶜ : Finset (Fin n)).card : ℝ) ≠ 0 := by
            exact Nat.cast_ne_zero.2 (Nat.ne_of_gt hcard_pos)
          exact (mul_eq_zero.mp this).resolve_left hcard_ne
        -- Any nonempty coefficient is an `insert`.
        intro S hS
        rcases Finset.nonempty_iff_ne_empty.2 hS with ⟨i, hiS⟩
        have hi' : i ∉ S.erase i := by simp
        simpa [Finset.insert_erase hiS] using hinsert0 (T := S.erase i) (i := i) hi'
      -- The constant coefficient is forced to be 0 by slice vanishing.
      have : Nonempty (Slice n r) := by
        classical
        let base : Finset (Fin n) :=
          (Finset.univ : Finset (Fin r)).image (Fin.castLE hrn)
        have hbase : base.card = r := by
          classical
          simpa [base] using (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin r)))
            (f := Fin.castLE hrn) (Fin.castLE_injective hrn))
        exact ⟨⟨base, hbase⟩⟩
      have hcoeff_empty : p.coeff (∅ : Finset (Fin n)) = 0 := by
        classical
        let S0 : Slice n r := Classical.choice (inferInstance : Nonempty (Slice n r))
        have h0 : p.eval (indicatorVec S0.1) = 0 := by
          have := congrArg (fun f : Slice n r → ℝ => f S0) hp_slice
          simpa [restrictSlice] using this
        have hEval : p.eval (indicatorVec S0.1) = p.coeff (∅ : Finset (Fin n)) := by
          classical
          rw [MultilinearPoly.eval_indicatorVec]
          have hempty : (∅ : Finset (Fin n)) ∈ S0.1.powerset := by simp
          rw [← Finset.add_sum_erase _ _ hempty]
          have hzero : (∑ U ∈ S0.1.powerset.erase (∅ : Finset (Fin n)), p.coeff U) = 0 := by
            apply Finset.sum_eq_zero
            intro U hU
            have hUne : U ≠ ∅ := (Finset.mem_erase.mp hU).1
            simp [hcoeff_nonempty U hUne]
          simp [hzero]
        linarith
      -- Conclude `p = 0` by coefficientwise ext.
      ext S
      by_cases hS : S = ∅
      · subst hS
        simp [hcoeff_empty]
      · simp [hcoeff_nonempty S hS]

end FilmusUniqueness

end Slice
