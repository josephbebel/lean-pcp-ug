import PCP.BGHSV04.Routing.Butterfly.Wrapped
import PCP.BGHSV04.Routing.Butterfly.Channel

namespace PCP.BGHSV04
section



/-!
# Two-slot Beneš routing as forward walks in the wrapped de Bruijn graph

This file transports the Boolean two-slot Beneš carrier to edges of the wrapped de Bruijn graph
on `n`-bit words with `5n` layers. Layers `[0, n)` carry the first half of the Beneš route
(`channelFirstForwardEdge`), layers `[n, 3n)` the channel connector selected by the family bit
(`channelBenesMiddleForwardEdge`), and layers `[3n, 4n)` the second half of the route in either
family (`channelBenesFinalForwardEdge`). Each block is shown to be a walk of the wrapped graph,
consecutive blocks are shown to join, and the blocks are edge-injective (the last one family by
family). The first two blocks are combined into one edge-injective carrier on the first `3n`
layers (`channelFirstThreeForwardEdge`).
-/

noncomputable section

theorem boolFoldBitReverseRoutePrefix_to_forwardButterflyWalk {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    boolWordToZMod2 (foldBitReverseRoutePrefix hN x s) =
      forwardButterflyWalk hN (boolWordToZMod2 x)
        (finBranchToNat (fun i : Fin (2 * n) => foldBitReverseRouteBranch x i)) s.1 := by
  let allBranch : Fin (2 * n) → Bool := fun i => foldBitReverseRouteBranch x i
  let firstBranch : Fin n → Bool := foldLeftRightBranch x
  let secondBranch : Fin n → Bool :=
    foldLeftBranch (foldRightWord (foldLeftWord x))
  by_cases hs : s.1 < n
  · have hfull := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN s.1 (by omega) firstBranch x
    calc
      boolWordToZMod2 (foldBitReverseRoutePrefix hN x s) =
          boolWordToZMod2 (forwardButterflyWordWalkFull hN s.1 (by omega)
            firstBranch x) := by
        simp [foldBitReverseRoutePrefix, hs, firstBranch]
      _ = forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat firstBranch) s.1 := hfull
      _ = forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat allBranch) s.1 := by
        apply forwardButterflyWalk_eq_of_prefix hN _
          (finBranchToNat firstBranch) (finBranchToNat allBranch) s.1
        intro q hq
        have hqn : q < n := by omega
        have hq2 : q < 2 * n := by omega
        rw [finBranchToNat_at_lt firstBranch hqn,
          finBranchToNat_at_lt allBranch hq2]
        simp [firstBranch, allBranch, foldBitReverseRouteBranch, hqn]
  · let k : ℕ := s.1 - n
    have hk : k ≤ n := by
      dsimp [k]
      omega
    have hprefixWord :
        foldBitReverseRoutePrefix hN x s =
          forwardButterflyWordWalkFull hN k hk secondBranch
            (forwardButterflyWordWalkFull hN n (by omega) firstBranch x) := by
      simp [foldBitReverseRoutePrefix, hs, k, firstBranch, secondBranch]
    have hsecond := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN k hk secondBranch
        (forwardButterflyWordWalkFull hN n (by omega) firstBranch x)
    have hfirst := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN n (by omega) firstBranch x
    have hfirstWalk :
        forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat firstBranch) n =
          forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat allBranch) n := by
      apply forwardButterflyWalk_eq_of_prefix hN _
        (finBranchToNat firstBranch) (finBranchToNat allBranch) n
      intro q hq
      have hqn : q < n := by omega
      have hq2 : q < 2 * n := by omega
      rw [finBranchToNat_at_lt firstBranch hqn,
        finBranchToNat_at_lt allBranch hq2]
      simp [firstBranch, allBranch, foldBitReverseRouteBranch, hqn]
    have hsecondBranch :
        forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x)
              (finBranchToNat allBranch) n)
            (finBranchToNat secondBranch) k =
          forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x)
              (finBranchToNat allBranch) n)
            (fun q => finBranchToNat allBranch (n + q)) k := by
      apply forwardButterflyWalk_eq_of_prefix hN _
        (finBranchToNat secondBranch) (fun q => finBranchToNat allBranch (n + q)) k
      intro q hq
      have hqn : q < n := by omega
      have hnq : n + q < 2 * n := by omega
      rw [finBranchToNat_at_lt secondBranch hqn,
        finBranchToNat_at_lt allBranch hnq]
      simp [secondBranch, allBranch, foldBitReverseRouteBranch]
    have hconcat := forwardButterflyWalk_add_of_period hN
      (boolWordToZMod2 x) (finBranchToNat allBranch) n k (Nat.mod_self n)
    calc
      boolWordToZMod2 (foldBitReverseRoutePrefix hN x s) =
          boolWordToZMod2
            (forwardButterflyWordWalkFull hN k hk secondBranch
              (forwardButterflyWordWalkFull hN n (by omega) firstBranch x)) := by
        rw [hprefixWord]
      _ = forwardButterflyWalk hN
          (boolWordToZMod2
            (forwardButterflyWordWalkFull hN n (by omega) firstBranch x))
          (finBranchToNat secondBranch) k := hsecond
      _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat firstBranch) n)
          (finBranchToNat secondBranch) k := by
        rw [hfirst]
      _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat allBranch) n)
          (finBranchToNat secondBranch) k := by
        exact congrArg (fun v =>
          forwardButterflyWalk hN v (finBranchToNat secondBranch) k) hfirstWalk
      _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat allBranch) n)
          (fun q => finBranchToNat allBranch (n + q)) k := hsecondBranch
      _ = forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat allBranch) (n + k) := hconcat.symm
      _ = forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat allBranch) s.1 := by
        congr 1
        dsimp [k]
        omega

/-- Starting at a layer divisible by `N`, and for at most `2N` steps, the wrapped de Bruijn walk
agrees with the forward butterfly walk `forwardButterflyWalk` with the same labels. -/
theorem forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (start : Fin l)
    (hperiod : start.1 % N = 0) (hspan : start.1 + 2 * N ≤ l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool)
    {s : ℕ} (hs : s ≤ 2 * N) :
    (wrappedDeBruijnWalk (N := N) (l := l) hN hl
      (start, source) branch s).2 =
      forwardButterflyWalk hN source branch s := by
  induction s with
  | zero =>
      rfl
  | succ s ih =>
      have hslt : s < 2 * N := by omega
      have hlayer :
          (wrappedDeBruijnWalk (N := N) (l := l) hN hl
            (start, source) branch s).1 =
            ⟨start.1 + s, by omega⟩ := by
        rw [wrappedDeBruijnWalk_layer]
        apply Fin.ext
        have hsum : start.1 + s < l := by omega
        exact Nat.mod_eq_of_lt hsum
      have hmod : (start.1 + s) % N = s % N := by
        calc
          (start.1 + s) % N = (start.1 % N + s % N) % N := by
            rw [Nat.add_mod]
          _ = s % N := by
            simp [hperiod]
      have hcoord :
          (⟨(start.1 + s) % N, Nat.mod_lt _ hN⟩ : Fin N) =
            ⟨s % N, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext
        exact hmod
      simp only [wrappedDeBruijnWalk, forwardButterflyWalk]
      rw [ih (by omega), hlayer]
      calc
        (wrappedDeBruijnNeighbor hN hl ⟨start.1 + s, by omega⟩
            (branch s)
            (forwardButterflyWalk hN source branch s)).2 =
            forwardButterflyStep hN (start.1 + s) (branch s)
              (forwardButterflyWalk hN source branch s) :=
          wrappedNeighbor_second_eq_forwardButterflyStep hN hl
            ⟨start.1 + s, by omega⟩ (branch s)
            (forwardButterflyWalk hN source branch s)
        _ = forwardButterflyStep hN s (branch s)
              (forwardButterflyWalk hN source branch s) := by
          simp [forwardButterflyStep, hcoord]

/-- The `s`-th edge, in layer `n + s`, of the bit-reversal (canonical) connector from the word
`x`, as a wrapped de Bruijn edge. -/
noncomputable def channelCanonicalMiddleForwardEdge {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨n + s.1, by omega⟩,
      boolWordToZMod2 (foldBitReverseRoutePrefix hN x s)),
    foldBitReverseRouteBranch x s)

theorem channelCanonicalMiddleForwardEdge_eq_alignedWrappedEdge
    {n : ℕ} (hN : 0 < n) (x : Fin n → Bool) (s : Fin (2 * n)) :
    channelCanonicalMiddleForwardEdge hN x s =
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        (⟨n, by omega⟩, boolWordToZMod2 x)
        (finBranchToNat (fun i : Fin (2 * n) =>
          foldBitReverseRouteBranch x i)) s.1,
        foldBitReverseRouteBranch x s) := by
  let allBranch : Fin (2 * n) → Bool :=
    fun i => foldBitReverseRouteBranch x i
  have hstate := boolFoldBitReverseRoutePrefix_to_forwardButterflyWalk
    hN x s
  have hwrapped :=
    forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
      (N := n) (l := 5 * n) hN (by omega) ⟨n, by omega⟩ (by simp) (by nlinarith)
      (boolWordToZMod2 x) (finBranchToNat allBranch) (s := s.1) (by omega)
  have hstate' :
      boolWordToZMod2 (foldBitReverseRoutePrefix hN x s) =
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩, boolWordToZMod2 x)
          (finBranchToNat allBranch) s.1).2 := by
    rw [hstate]
    exact hwrapped.symm
  apply Prod.ext
  · apply Prod.ext
    · rw [wrappedDeBruijnWalk_layer]
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simpa [channelCanonicalMiddleForwardEdge, allBranch] using hstate'
  · rfl

/-- The `s`-th connector edge of packet `z`, in layer `n + s`: the edge of the channel family
selected by `route z n`, started at the word reached after the first `n` Beneš stages. -/
noncomputable def channelBenesMiddleForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨n + s.1, by omega⟩,
      boolWordToZMod2 (channelBenesMiddleEdge hN route z s).1.2),
    (channelBenesMiddleEdge hN route z s).2)

theorem channelBenesMiddleForwardEdge_family_false
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n))
    (hfamily : ¬ route z ⟨n, by omega⟩) :
    channelBenesMiddleForwardEdge hN route z s =
      channelCanonicalMiddleForwardEdge hN
        (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s := by
  simp [channelBenesMiddleForwardEdge, channelBenesMiddleEdge,
    channelTwoFamilyEdge, channelCanonicalMiddleForwardEdge,
    foldBitReverseRouteEdge, hfamily]

theorem boolChannelComplementWalk_to_forwardButterflyWalk
    {n : ℕ} (hN : 0 < n) (x : Fin n → Bool)
    {k : ℕ} (hk : k ≤ 2 * n) :
    boolWordToZMod2 (channelComplementWalk hN k hk x) =
      forwardButterflyWalk hN (boolWordToZMod2 x)
        (finBranchToNat (fun s : Fin (2 * n) =>
          channelComplementBranch hN x s)) k := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      have hk' : k ≤ 2 * n := by omega
      rw [channelComplementWalk]
      change boolWordToZMod2
          (butterflyCoordinateStep ⟨k % n, Nat.mod_lt _ hN⟩
            (channelComplementBranch hN x ⟨k, by omega⟩)
            (channelComplementWalk hN k (by omega) x)) =
        forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat (fun s : Fin (2 * n) =>
            channelComplementBranch hN x s)) (k + 1)
      rw [butterflyCoordinateStep_to_forwardButterflyStep (hN := hN), ih hk']
      simp only [forwardButterflyWalk]
      rw [show finBranchToNat (fun s : Fin (2 * n) =>
          channelComplementBranch hN x s) k =
          channelComplementBranch hN x ⟨k, by omega⟩ by
        exact finBranchToNat_at_lt _ (by omega)]
      simp [forwardButterflyStep]

/-- The `s`-th edge, in layer `n + s`, of the complement connector from the word `x`, as a
wrapped de Bruijn edge. -/
noncomputable def channelComplementMiddleForwardEdge {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨n + s.1, by omega⟩,
      boolWordToZMod2 (channelComplementWalk hN s.1 (by omega) x)),
    channelComplementBranch hN x s)

theorem channelComplementMiddleForwardEdge_eq_alignedWrappedEdge
    {n : ℕ} (hN : 0 < n) (x : Fin n → Bool) (s : Fin (2 * n)) :
    channelComplementMiddleForwardEdge hN x s =
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        (⟨n, by omega⟩, boolWordToZMod2 x)
        (finBranchToNat (fun i : Fin (2 * n) =>
          channelComplementBranch hN x i)) s.1,
        channelComplementBranch hN x s) := by
  let allBranch : Fin (2 * n) → Bool :=
    fun i => channelComplementBranch hN x i
  have hstate := boolChannelComplementWalk_to_forwardButterflyWalk
    hN x (k := s.1) (by omega)
  have hwrapped :=
    forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
      (N := n) (l := 5 * n) hN (by omega) ⟨n, by omega⟩ (by simp) (by nlinarith)
      (boolWordToZMod2 x) (finBranchToNat allBranch) (s := s.1) (by omega)
  have hstate' :
      boolWordToZMod2 (channelComplementWalk hN s.1 (by omega) x) =
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩, boolWordToZMod2 x)
          (finBranchToNat allBranch) s.1).2 := by
    calc
      boolWordToZMod2 (channelComplementWalk hN s.1 (by omega) x) =
          forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat allBranch) s.1 := by
        simpa [allBranch] using hstate
      _ = _ := hwrapped.symm
  apply Prod.ext
  · apply Prod.ext
    · rw [wrappedDeBruijnWalk_layer]
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simpa [channelComplementMiddleForwardEdge, allBranch] using hstate'
  · rfl

theorem channelBenesMiddleForwardEdge_family_true
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n))
    (hfamily : route z ⟨n, by omega⟩) :
    channelBenesMiddleForwardEdge hN route z s =
      channelComplementMiddleForwardEdge hN
        (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s := by
  simp [channelBenesMiddleForwardEdge, channelBenesMiddleEdge,
    channelTwoFamilyEdge, channelComplementMiddleForwardEdge,
    channelComplementEdge, hfamily]

theorem channelBenesMiddleForwardEdge_eq_selectedAlignedWrappedEdge
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    channelBenesMiddleForwardEdge hN route z s =
      if route z ⟨n, by omega⟩ then
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩,
            boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
          (finBranchToNat (fun i : Fin (2 * n) =>
            channelComplementBranch hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) s.1,
          channelComplementBranch hN
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s)
      else
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩,
            boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
          (finBranchToNat (fun i : Fin (2 * n) =>
            foldBitReverseRouteBranch
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) s.1,
          foldBitReverseRouteBranch
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s) := by
  by_cases hfamily : route z ⟨n, by omega⟩
  · rw [ite_eq_left hfamily]
    exact (channelBenesMiddleForwardEdge_family_true hN route z s hfamily).trans
      (channelComplementMiddleForwardEdge_eq_alignedWrappedEdge hN
        (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s)
  · rw [ite_eq_right hfamily]
    exact (channelBenesMiddleForwardEdge_family_false hN route z s hfamily).trans
      (channelCanonicalMiddleForwardEdge_eq_alignedWrappedEdge hN
        (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s)

/-- If the Beneš route is edge-injective, the connector edges of distinct (packet, step) pairs are
distinct. -/
theorem channelBenesMiddleForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      channelBenesMiddleForwardEdge hN route z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have hstage : s = t := by
    have hs := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
    have hsval : n + s.1 = n + t.1 := by
      simpa [channelBenesMiddleForwardEdge] using hs
    apply Fin.ext
    omega
  subst t
  have hprefix :
      (channelBenesMiddleEdge hN route z s).1.2 =
        (channelBenesMiddleEdge hN route w s).1.2 := by
    have hv := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
    apply boolWordToZMod2_injective
    simpa [channelBenesMiddleForwardEdge] using hv
  have hbranch :
      (channelBenesMiddleEdge hN route z s).2 =
        (channelBenesMiddleEdge hN route w s).2 := by
    simpa [channelBenesMiddleForwardEdge] using congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.2) h
  have hraw : channelBenesMiddleEdge hN route z s =
      channelBenesMiddleEdge hN route w s := by
    apply Prod.ext
    · apply Prod.ext
      · simp only [channelBenesMiddleEdge, channelTwoFamilyEdge]
        split <;> split <;>
          simp [channelComplementEdge, foldBitReverseRouteEdge]
      · exact hprefix
    · exact hbranch
  have hconnector :
      (route z ⟨n, by omega⟩,
        benesTwoStagePrefix hN route z ⟨n, by omega⟩, s) =
      (route w ⟨n, by omega⟩,
        benesTwoStagePrefix hN route w ⟨n, by omega⟩, s) := by
    exact channelTwoFamilyEdge_injective hN (by
      simpa [channelBenesMiddleEdge] using hraw)
  have hfamily : route z ⟨n, by omega⟩ = route w ⟨n, by omega⟩ :=
    congrArg Prod.fst hconnector
  have hmid : benesTwoStagePrefix hN route z ⟨n, by omega⟩ =
      benesTwoStagePrefix hN route w ⟨n, by omega⟩ :=
    congrArg (fun v : Bool × ((Fin n → Bool) × Fin (2 * n)) => v.2.1)
      hconnector
  have hbenes : benesTwoRouteEdge hN route z ⟨n, by omega⟩ =
      benesTwoRouteEdge hN route w ⟨n, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hmid
    · exact hfamily
  have hpack := hroute (show
      (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route u.1 u.2)
        (z, ⟨n, by omega⟩) =
      (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route u.1 u.2)
        (w, ⟨n, by omega⟩) from hbenes)
  have hzw : z = w := congrArg Prod.fst hpack
  exact Prod.ext hzw rfl

/-- Consecutive connector edges of a packet form a walk in the wrapped graph. -/
theorem channelBenesMiddleForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n))
    (hs : s.1 + 1 < 2 * n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelBenesMiddleForwardEdge hN route z s) =
      (channelBenesMiddleForwardEdge hN route z ⟨s.1 + 1, by omega⟩).1 := by
  let next : Fin (2 * n) := ⟨s.1 + 1, by omega⟩
  have hcurrent := channelBenesMiddleForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z s
  have hnext := channelBenesMiddleForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z next
  rw [hcurrent, hnext]
  by_cases hfamily : route z ⟨n, by omega⟩
  · simp [hfamily]
    have hbranch :
        finBranchToNat (fun i : Fin (2 * n) =>
          channelComplementBranch hN
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i) s.1 =
          channelComplementBranch hN
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s :=
      finBranchToNat_at_lt _ s.isLt
    rw [← hbranch]
    simp [next, wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk]
  · simp [hfamily]
    have hbranch :
        finBranchToNat (fun i : Fin (2 * n) =>
          foldBitReverseRouteBranch
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i) s.1 =
          foldBitReverseRouteBranch
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) s :=
      finBranchToNat_at_lt _ s.isLt
    rw [← hbranch]
    simp [next, wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk]

/-- The `k`-th edge, in layer `k < n`, of the first half of the Beneš route of packet `z`, as a
wrapped de Bruijn edge. -/
def channelFirstForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨k.1, by omega⟩,
      boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨k.1, by omega⟩)),
    route z ⟨k.1, by omega⟩)

theorem channelFirstForwardEdge_eq_wrappedRouteEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    channelFirstForwardEdge hN route z k =
      wrappedDeBruijnRouteEdge hN (by omega) (boolWordToZMod2 z.1)
        (finBranchToNat (fun i : Fin n => route z ⟨i.1, by omega⟩))
          ⟨k.1, by omega⟩ := by
  let firstBranch : Fin n → Bool := fun i => route z ⟨i.1, by omega⟩
  have hprefixWord :
      benesTwoStagePrefix hN route z ⟨k.1, by omega⟩ =
        forwardButterflyWordWalkFull hN k.1 (by omega) firstBranch z.1 := by
    calc
      benesTwoStagePrefix hN route z ⟨k.1, by omega⟩ =
          forwardButterflyWordWalk hN k.1 (by omega)
            (fun i : Fin k.1 => firstBranch ⟨i.1, by omega⟩) z.1 := by
        simpa [benesTwoStagePrefix, firstBranch] using
          benesTwoStageWalk_prefix_forward hN k.1 (by omega)
            (fun i : Fin k.1 => route z ⟨i.1, by omega⟩) z.1
      _ = forwardButterflyWordWalkFull hN k.1 (by omega) firstBranch z.1 := by
        symm
        exact forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk
          hN k.1 (by omega) firstBranch z.1
  have hbool :
      boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨k.1, by omega⟩) =
        forwardButterflyWalk hN (boolWordToZMod2 z.1)
          (finBranchToNat firstBranch) k.1 := by
    rw [hprefixWord]
    exact boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN k.1 (by omega) firstBranch z.1
  have hwrapped := forwardButterflyWalk_eq_wrappedWalk (l := 5 * n) hN (by omega)
    (boolWordToZMod2 z.1) (finBranchToNat firstBranch) (s := k.1) (by omega)
  have hbranch : finBranchToNat firstBranch k.1 = route z ⟨k.1, by omega⟩ := by
    simpa [firstBranch] using finBranchToNat_at_lt firstBranch k.isLt
  simp only [channelFirstForwardEdge, wrappedDeBruijnRouteEdge]
  rw [hbool, ← hwrapped, hbranch]
  have hbranchFn :
      finBranchToNat firstBranch =
        finBranchToNat (fun i : Fin n => route z ⟨i.1, by omega⟩) := by
    rfl
  rw [hbranchFn]
  apply Prod.ext
  · apply Prod.ext
    · rw [wrappedDeBruijnWalk_layer]
      apply Fin.ext
      simp only [Nat.zero_add]
      exact (Nat.mod_eq_of_lt (show k.1 < 5 * n by omega)).symm
    · rfl
  · rfl

/-- If the Beneš route is edge-injective, the first-block edges of distinct (packet, step) pairs
are distinct. -/
theorem channelFirstForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin n =>
      channelFirstForwardEdge hN route z.1 z.2) := by
  rintro ⟨z, k⟩ ⟨w, l⟩ h
  have hstage : k = l := by
    have hs := congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1) h
    apply Fin.ext
    simpa [channelFirstForwardEdge] using congrArg Fin.val hs
  subst l
  have hprefix : benesTwoStagePrefix hN route z ⟨k.1, by omega⟩ =
      benesTwoStagePrefix hN route w ⟨k.1, by omega⟩ := by
    have hv := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
    have hv' := congrArg (fun v : Fin n → ZMod 2 =>
        v) hv
    simpa [channelFirstForwardEdge, boolWordToZMod2] using
      boolWordToZMod2_injective hv'
  have hbranch : route z ⟨k.1, by omega⟩ = route w ⟨k.1, by omega⟩ := by
    simpa [channelFirstForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.2) h
  have hraw : benesTwoRouteEdge hN route z ⟨k.1, by omega⟩ =
      benesTwoRouteEdge hN route w ⟨k.1, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · exact hbranch
  have hpack := hroute (show
      (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route u.1 u.2)
        (z, ⟨k.1, by omega⟩) =
      (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route u.1 u.2)
        (w, ⟨k.1, by omega⟩) from hraw)
  have hzw : z = w := congrArg Prod.fst hpack
  exact Prod.ext hzw rfl

theorem channelFirstForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) (hk : k.1 + 1 < n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelFirstForwardEdge hN route z k) =
      (channelFirstForwardEdge hN route z ⟨k.1 + 1, by omega⟩).1 := by
  let next : Fin n := ⟨k.1 + 1, by omega⟩
  rw [channelFirstForwardEdge_eq_wrappedRouteEdge hN route z k,
    channelFirstForwardEdge_eq_wrappedRouteEdge hN route z next]
  simpa [next, wrappedDeBruijnRouteEdge] using
    (wrappedDeBruijnRouteEdge_target (N := n) (l := 5 * n) hN (by omega)
      (boolWordToZMod2 z.1)
      (finBranchToNat (fun i : Fin n => route z ⟨i.1, by omega⟩))
      ⟨k.1, by omega⟩)

theorem channelFirstForwardEdge_final_target {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelFirstForwardEdge hN route z ⟨n - 1, by omega⟩) =
      (⟨n, by omega⟩,
        boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let firstBranch : Fin n → Bool := fun i => route z ⟨i.1, by omega⟩
  have hprefixWord :
      benesTwoStagePrefix hN route z ⟨n, by omega⟩ =
        forwardButterflyWordWalkFull hN n (by omega) firstBranch z.1 := by
    calc
      benesTwoStagePrefix hN route z ⟨n, by omega⟩ =
          forwardButterflyWordWalk hN n (by omega)
            (fun i : Fin n => firstBranch ⟨i.1, by omega⟩) z.1 := by
        simpa [benesTwoStagePrefix, firstBranch] using
          benesTwoStageWalk_prefix_forward hN n (by omega)
            (fun i : Fin n => route z ⟨i.1, by omega⟩) z.1
      _ = forwardButterflyWordWalkFull hN n (by omega) firstBranch z.1 := by
        symm
        exact forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk
          hN n (by omega) firstBranch z.1
  have hstate :
      boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨n, by omega⟩) =
        forwardButterflyWalk hN (boolWordToZMod2 z.1)
          (finBranchToNat firstBranch) n := by
    rw [hprefixWord]
    exact boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN n (by omega) firstBranch z.1
  rw [channelFirstForwardEdge_eq_wrappedRouteEdge hN route z last,
    wrappedDeBruijnRouteEdge_target]
  have hbranchFn :
      finBranchToNat (fun i : Fin n => route z ⟨i.1, by omega⟩) =
        finBranchToNat firstBranch := by
    rfl
  rw [hbranchFn]
  have hlast : last.1 + 1 = n := by
    dsimp [last]
    omega
  rw [hlast]
  have hwalk := forwardButterflyWalk_eq_wrappedWalk
    (N := n) (l := 5 * n) hN (by omega)
    (boolWordToZMod2 z.1) (finBranchToNat firstBranch) (s := n) (by omega)
  apply Prod.ext
  · rw [wrappedDeBruijnWalk_layer]
    apply Fin.ext
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt (show n < 5 * n by nlinarith)
  · rw [hwalk, hstate]

theorem channelBenesMiddleForwardEdge_source {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    (channelBenesMiddleForwardEdge hN route z ⟨0, by omega⟩).1 =
      (⟨n, by omega⟩,
        boolWordToZMod2 (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) := by
  by_cases hfamily : route z ⟨n, by omega⟩
  · simp [channelBenesMiddleForwardEdge, channelBenesMiddleEdge,
      channelTwoFamilyEdge, channelComplementEdge, channelComplementWalk,
      hfamily]
  · simp [channelBenesMiddleForwardEdge, channelBenesMiddleEdge,
      channelTwoFamilyEdge, foldBitReverseRouteEdge,
      foldBitReverseRoutePrefix, forwardButterflyWordWalkFull, hN, hfamily]

/-- The first block ends where the connector starts. -/
theorem channelFirstForwardEdge_final_target_eq_middle_source
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelFirstForwardEdge hN route z ⟨n - 1, by omega⟩) =
      (channelBenesMiddleForwardEdge hN route z ⟨0, by omega⟩).1 := by
  rw [channelFirstForwardEdge_final_target hN route z,
    channelBenesMiddleForwardEdge_source hN route z]

/-- The `k`-th edge, in layer `3n + k`, of the second half of the Beneš route following the
bit-reversal connector (family `false`). -/
noncomputable def channelCanonicalFinalForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨3 * n + k.1, by omega⟩,
      boolWordToZMod2 (channelCanonicalFinalEdge hN route z k).1.2),
    (channelCanonicalFinalEdge hN route z k).2)

theorem channelCanonicalFinalForwardEdge_eq_alignedWrappedEdge
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    channelCanonicalFinalForwardEdge hN route z k =
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        (⟨3 * n, by omega⟩,
          boolWordToZMod2
            (bitReverseWord
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
        (finBranchToNat (fun i : Fin n => route z ⟨n + i.1, by omega⟩)) k.1,
      route z ⟨n + k.1, by omega⟩) := by
  let secondBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  have hbool :
      boolWordToZMod2 (channelCanonicalFinalEdge hN route z k).1.2 =
        forwardButterflyWalk hN
          (boolWordToZMod2
            (bitReverseWord
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat secondBranch) k.1 := by
    change boolWordToZMod2
        (forwardButterflyWordWalkFull hN k.1 (by omega) secondBranch
          (bitReverseWord
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) = _
    exact boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN k.1 (by omega) secondBranch
        (bitReverseWord
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
  have hwrapped :=
    forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
      (N := n) (l := 5 * n) hN (by omega) ⟨3 * n, by omega⟩ (by simp)
      (by nlinarith)
      (boolWordToZMod2
        (bitReverseWord
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
      (finBranchToNat secondBranch) (s := k.1) (by omega)
  have hstate :
      boolWordToZMod2 (channelCanonicalFinalEdge hN route z k).1.2 =
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (bitReverseWord
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat secondBranch) k.1).2 :=
    hbool.trans hwrapped.symm
  have hbranch :
      (channelCanonicalFinalEdge hN route z k).2 =
        route z ⟨n + k.1, by omega⟩ := by
    rfl
  apply Prod.ext
  · apply Prod.ext
    · simp only [channelCanonicalFinalForwardEdge]
      rw [wrappedDeBruijnWalk_layer]
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simpa [channelCanonicalFinalForwardEdge, secondBranch] using hstate
  · exact hbranch

/-- The `k`-th edge, in layer `3n + k`, of the second half of the Beneš route following the
complement connector (family `true`), with the labels of the upper half toggled
(`channelHighToggleBranch`). -/
noncomputable def channelComplementFinalForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    WrappedDeBruijnEdge n (5 * n) :=
  ((⟨3 * n + k.1, by omega⟩,
      boolWordToZMod2 (channelComplementFinalEdge hN route z k).1.2),
    (channelComplementFinalEdge hN route z k).2)

theorem channelComplementFinalForwardEdge_eq_alignedWrappedEdge
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    channelComplementFinalForwardEdge hN route z k =
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        (⟨3 * n, by omega⟩,
          boolWordToZMod2
            (channelComplementEndpoint hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
        (finBranchToNat (channelHighToggleBranch (fun i : Fin n =>
          route z ⟨n + i.1, by omega⟩))) k.1,
      channelHighToggleBranch (fun i : Fin n =>
        route z ⟨n + i.1, by omega⟩) ⟨k.1, by omega⟩) := by
  let secondBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  let finalBranch : Fin n → Bool := channelHighToggleBranch secondBranch
  have hbool :
      boolWordToZMod2 (channelComplementFinalEdge hN route z k).1.2 =
        forwardButterflyWalk hN
          (boolWordToZMod2
            (channelComplementEndpoint hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat finalBranch) k.1 := by
    change boolWordToZMod2
        (forwardButterflyWordWalkFull hN k.1 (by omega) finalBranch
          (channelComplementEndpoint hN
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) = _
    exact boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
      hN k.1 (by omega) finalBranch
        (channelComplementEndpoint hN
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
  have hwrapped :=
    forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
      (N := n) (l := 5 * n) hN (by omega) ⟨3 * n, by omega⟩ (by simp)
      (by nlinarith)
      (boolWordToZMod2
        (channelComplementEndpoint hN
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
      (finBranchToNat finalBranch) (s := k.1) (by omega)
  have hstate :
      boolWordToZMod2 (channelComplementFinalEdge hN route z k).1.2 =
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (channelComplementEndpoint hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat finalBranch) k.1).2 :=
    hbool.trans hwrapped.symm
  have hbranch :
      (channelComplementFinalEdge hN route z k).2 =
        channelHighToggleBranch secondBranch ⟨k.1, by omega⟩ := by
    rfl
  apply Prod.ext
  · apply Prod.ext
    · simp only [channelComplementFinalForwardEdge]
      rw [wrappedDeBruijnWalk_layer]
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simpa [channelComplementFinalForwardEdge, secondBranch, finalBranch] using hstate
  · exact hbranch

/-- The `k`-th edge, in layer `3n + k`, of the fourth block of packet `z`, in the family selected
by `route z n`. -/
noncomputable def channelBenesFinalForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    WrappedDeBruijnEdge n (5 * n) :=
  if route z ⟨n, by omega⟩ then
    channelComplementFinalForwardEdge hN route z k
  else
    channelCanonicalFinalForwardEdge hN route z k

theorem channelCanonicalFinalForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin n =>
      channelCanonicalFinalForwardEdge hN route z.1 z.2) := by
  rintro ⟨z, k⟩ ⟨w, l⟩ h
  have hstage : k = l := by
    have hs := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1) h
    apply Fin.ext
    simpa [channelCanonicalFinalForwardEdge] using congrArg Fin.val hs
  subst l
  have hprefix :
      (channelCanonicalFinalEdge hN route z k).1.2 =
        (channelCanonicalFinalEdge hN route w k).1.2 := by
    have hv := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
    apply boolWordToZMod2_injective
    simpa [channelCanonicalFinalForwardEdge] using hv
  have hbranch :
      (channelCanonicalFinalEdge hN route z k).2 =
        (channelCanonicalFinalEdge hN route w k).2 := by
    simpa [channelCanonicalFinalForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.2) h
  have hraw :
      channelCanonicalFinalEdge hN route z k =
        channelCanonicalFinalEdge hN route w k := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · exact hbranch
  exact (channelCanonicalFinalEdge_injective hN route hroute) hraw

theorem channelComplementFinalForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin n =>
      channelComplementFinalForwardEdge hN route z.1 z.2) := by
  rintro ⟨z, k⟩ ⟨w, l⟩ h
  have hstage : k = l := by
    have hs := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1) h
    apply Fin.ext
    simpa [channelComplementFinalForwardEdge] using congrArg Fin.val hs
  subst l
  have hprefix :
      (channelComplementFinalEdge hN route z k).1.2 =
        (channelComplementFinalEdge hN route w k).1.2 := by
    have hv := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
    apply boolWordToZMod2_injective
    simpa [channelComplementFinalForwardEdge] using hv
  have hbranch :
      (channelComplementFinalEdge hN route z k).2 =
        (channelComplementFinalEdge hN route w k).2 := by
    simpa [channelComplementFinalForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.2) h
  have hraw :
      channelComplementFinalEdge hN route z k =
        channelComplementFinalEdge hN route w k := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · exact hbranch
  exact (channelComplementFinalEdge_injective hN route hroute) hraw

theorem channelBenesFinalForwardEdge_eq_selectedAlignedWrappedEdge
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    channelBenesFinalForwardEdge hN route z k =
      if route z ⟨n, by omega⟩ then
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (channelComplementEndpoint hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat (channelHighToggleBranch (fun i : Fin n =>
            route z ⟨n + i.1, by omega⟩))) k.1,
        channelHighToggleBranch (fun i : Fin n =>
          route z ⟨n + i.1, by omega⟩) ⟨k.1, by omega⟩)
      else
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (bitReverseWord
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
          (finBranchToNat (fun i : Fin n => route z ⟨n + i.1, by omega⟩)) k.1,
        route z ⟨n + k.1, by omega⟩) := by
  by_cases hfamily : route z ⟨n, by omega⟩
  · simp only [channelBenesFinalForwardEdge, hfamily]
    exact channelComplementFinalForwardEdge_eq_alignedWrappedEdge hN route z k
  · simp only [channelBenesFinalForwardEdge, hfamily]
    exact channelCanonicalFinalForwardEdge_eq_alignedWrappedEdge hN route z k

/-- Consecutive fourth-block edges of a packet form a walk in the wrapped graph. -/
theorem channelBenesFinalForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n)
    (hk : k.1 + 1 < n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelBenesFinalForwardEdge hN route z k) =
      (channelBenesFinalForwardEdge hN route z ⟨k.1 + 1, by omega⟩).1 := by
  let next : Fin n := ⟨k.1 + 1, by omega⟩
  have hcurrent := channelBenesFinalForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z k
  have hnext := channelBenesFinalForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z next
  rw [hcurrent, hnext]
  by_cases hfamily : route z ⟨n, by omega⟩
  · simp [hfamily]
    have hbranch :
        finBranchToNat (channelHighToggleBranch (fun i : Fin n =>
          route z ⟨n + i.1, by omega⟩)) k.1 =
          channelHighToggleBranch (fun i : Fin n =>
            route z ⟨n + i.1, by omega⟩) ⟨k.1, by omega⟩ :=
      finBranchToNat_at_lt _ k.isLt
    rw [← hbranch]
    simp [next, wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk]
  · simp [hfamily]
    have hbranch :
        finBranchToNat (fun i : Fin n => route z ⟨n + i.1, by omega⟩) k.1 =
          route z ⟨n + k.1, by omega⟩ :=
      finBranchToNat_at_lt _ k.isLt
    rw [← hbranch]
    simp [next, wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk]

theorem channelBenesFinalForwardEdge_source {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    (channelBenesFinalForwardEdge hN route z ⟨0, by omega⟩).1 =
      if route z ⟨n, by omega⟩ then
        (⟨3 * n, by omega⟩,
          boolWordToZMod2
            (channelComplementEndpoint hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
      else
        (⟨3 * n, by omega⟩,
          boolWordToZMod2
            (bitReverseWord
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) := by
  have h := channelBenesFinalForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z ⟨0, by omega⟩
  rw [h]
  by_cases hfamily : route z ⟨n, by omega⟩
  · simp [hfamily, wrappedDeBruijnWalk]
  · simp [hfamily, wrappedDeBruijnWalk]

/-- The connector ends where the fourth block starts. -/
theorem channelBenesMiddleForwardEdge_final_target_eq_final_source
    {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelBenesMiddleForwardEdge hN route z ⟨2 * n - 1, by omega⟩) =
      (channelBenesFinalForwardEdge hN route z ⟨0, by omega⟩).1 := by
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hcurrent := channelBenesMiddleForwardEdge_eq_selectedAlignedWrappedEdge
    hN route z last
  have hfinal := channelBenesFinalForwardEdge_source hN route z
  by_cases hfamily : route z ⟨n, by omega⟩
  · rw [hcurrent, hfinal]
    simp [hfamily]
    have hwrap2 :=
      forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
        (N := n) (l := 5 * n) hN (by omega) ⟨n, by omega⟩ (by simp)
        (by nlinarith)
        (boolWordToZMod2
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
        (finBranchToNat (fun i : Fin (2 * n) =>
          channelComplementBranch hN
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i))
        (s := 2 * n) le_rfl
    have hcomp := boolChannelComplementWalk_to_forwardButterflyWalk hN
      (benesTwoStagePrefix hN route z ⟨n, by omega⟩)
      (k := 2 * n) le_rfl
    have hstate :
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩,
            boolWordToZMod2
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
          (finBranchToNat (fun i : Fin (2 * n) =>
            channelComplementBranch hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) (2 * n)).2 =
          boolWordToZMod2
            (channelComplementEndpoint hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) := by
      calc
        _ = forwardButterflyWalk hN
            (boolWordToZMod2
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
            (finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) (2 * n) :=
          hwrap2
        _ = boolWordToZMod2
            (channelComplementWalk hN (2 * n) (by omega)
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) := hcomp.symm
        _ = _ := by rfl
    have hwalkEndpoint :
        wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩,
              boolWordToZMod2
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
            (finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) (2 * n) =
          (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (channelComplementEndpoint hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) := by
      apply Prod.ext
      · apply Fin.ext
        rw [wrappedDeBruijnWalk_layer]
        have hlt : n + 2 * n < 5 * n := by omega
        change (n + 2 * n) % (5 * n) = 3 * n
        calc
          (n + 2 * n) % (5 * n) = n + 2 * n := Nat.mod_eq_of_lt hlt
          _ = 3 * n := by omega
      · exact hstate
    calc
      wrappedDeBruijnEdgeTarget hN (by omega)
          (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩,
              boolWordToZMod2
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
            (finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) last.1,
            channelComplementBranch hN
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩) last) =
          (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩,
              boolWordToZMod2
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
            (finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i))
            (last.1 + 1)) := by
        have hbranch :
            finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i) last.1 =
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) last :=
          finBranchToNat_at_lt _ last.isLt
        rw [← hbranch]
        simp [wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk]
      _ = wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩,
              boolWordToZMod2
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))
            (finBranchToNat (fun i : Fin (2 * n) =>
              channelComplementBranch hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩) i)) (2 * n) := by
        congr 2
        dsimp [last]
        omega
      _ = (⟨3 * n, by omega⟩,
            boolWordToZMod2
              (channelComplementEndpoint hN
                (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) := hwalkEndpoint
  · rw [hcurrent, hfinal]
    simp [hfamily]
    let midpoint : Fin n → Bool := benesTwoStagePrefix hN route z ⟨n, by omega⟩
    let allBranch : Fin (2 * n) → Bool :=
      fun i => foldBitReverseRouteBranch midpoint i
    let firstBranch : Fin n → Bool := foldLeftRightBranch midpoint
    let secondBranch : Fin n → Bool :=
      foldLeftBranch (foldRightWord (foldLeftWord midpoint))
    have hwrap2 :=
      forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
        (N := n) (l := 5 * n) hN (by omega) ⟨n, by omega⟩ (by simp)
        (by nlinarith) (boolWordToZMod2 midpoint)
        (finBranchToNat allBranch) (s := 2 * n) le_rfl
    have hfold := foldBitReverseRouteWalk_to_forwardButterflyWalk hN midpoint
    have hfoldEndpoint :
        foldBitReverseRouteWalk hN midpoint = bitReverseWord midpoint :=
      (foldBitReverseRoute_correct hN).1 midpoint
    have hschedule :
        forwardButterflyWalk hN (boolWordToZMod2 midpoint)
            (finBranchToNat allBranch) (2 * n) =
          forwardButterflyWalk hN (boolWordToZMod2 midpoint)
            (twoSegmentBranch firstBranch secondBranch) (2 * n) := by
      apply forwardButterflyWalk_eq_of_prefix hN _
        (finBranchToNat allBranch) (twoSegmentBranch firstBranch secondBranch)
        (2 * n)
      intro q hq
      have hq2 : q < 2 * n := by omega
      rw [finBranchToNat_at_lt allBranch hq2]
      by_cases hqfirst : q < n
      · simp [allBranch, firstBranch, twoSegmentBranch,
          foldBitReverseRouteBranch, hqfirst]
      · have hqsecond : n ≤ q := by omega
        simp [allBranch, secondBranch, twoSegmentBranch,
          foldBitReverseRouteBranch, hqfirst, hq2]
    have hstate :
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          (⟨n, by omega⟩, boolWordToZMod2 midpoint)
          (finBranchToNat allBranch) (2 * n)).2 =
          boolWordToZMod2 (bitReverseWord midpoint) := by
      calc
        _ = forwardButterflyWalk hN (boolWordToZMod2 midpoint)
            (finBranchToNat allBranch) (2 * n) := hwrap2
        _ = forwardButterflyWalk hN (boolWordToZMod2 midpoint)
            (twoSegmentBranch firstBranch secondBranch) (2 * n) := hschedule
        _ = boolWordToZMod2 (foldBitReverseRouteWalk hN midpoint) := hfold.symm
        _ = _ := congrArg (boolWordToZMod2) hfoldEndpoint
    have hwalkEndpoint :
        wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩, boolWordToZMod2 midpoint)
            (finBranchToNat allBranch) (2 * n) =
          (⟨3 * n, by omega⟩, boolWordToZMod2 (bitReverseWord midpoint)) := by
      apply Prod.ext
      · apply Fin.ext
        rw [wrappedDeBruijnWalk_layer]
        have hlt : n + 2 * n < 5 * n := by omega
        change (n + 2 * n) % (5 * n) = 3 * n
        calc
          (n + 2 * n) % (5 * n) = n + 2 * n := Nat.mod_eq_of_lt hlt
          _ = 3 * n := by omega
      · exact hstate
    calc
      wrappedDeBruijnEdgeTarget hN (by omega)
          (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩, boolWordToZMod2 midpoint) (finBranchToNat allBranch)
            last.1, foldBitReverseRouteBranch midpoint last) =
            (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩, boolWordToZMod2 midpoint) (finBranchToNat allBranch)
            (last.1 + 1)) := by
        have hbranch :
            finBranchToNat allBranch last.1 =
              foldBitReverseRouteBranch midpoint last := by
          rw [finBranchToNat_at_lt]
        rw [← hbranch]
        simp [wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk, allBranch]
      _ = wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            (⟨n, by omega⟩, boolWordToZMod2 midpoint) (finBranchToNat allBranch)
            (2 * n) := by
        congr 2
        dsimp [last]
        omega
      _ = (⟨3 * n, by omega⟩, boolWordToZMod2 (bitReverseWord midpoint)) :=
        hwalkEndpoint

/-! ### The first `3n` layers as one forward carrier

The carrier below combines the first Beneš block and the family-selected connector. The fourth
block (`channelBenesFinalForwardEdge`) is not included: its injectivity across the two families
does not follow from edge-injectivity of `route` alone.
-/

/-- The `s`-th edge, in layer `s < 3n`, of packet `z`: a first-block edge for `s < n` and a
connector edge after that. -/
noncomputable def channelFirstThreeForwardEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (3 * n)) :
    WrappedDeBruijnEdge n (5 * n) :=
  if hs : s.1 < n then
    channelFirstForwardEdge hN route z ⟨s.1, by omega⟩
  else
    channelBenesMiddleForwardEdge hN route z ⟨s.1 - n, by omega⟩

lemma channelFirstThreeForwardEdge_stage {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (3 * n)) :
    (channelFirstThreeForwardEdge hN route z s).1.1.1 = s.1 := by
  by_cases hs : s.1 < n
  · simp [channelFirstThreeForwardEdge, channelFirstForwardEdge, hs]
  · simp [channelFirstThreeForwardEdge, channelBenesMiddleForwardEdge, hs]
    omega

/-- If the Beneš route is edge-injective, the edges of distinct (packet, layer) pairs in the first
`3n` layers are distinct. -/
theorem channelFirstThreeForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (3 * n) =>
      channelFirstThreeForwardEdge hN route z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have hstage : s.1 = t.1 := by
    calc
      s.1 = (channelFirstThreeForwardEdge hN route z s).1.1.1 :=
        (channelFirstThreeForwardEdge_stage hN route z s).symm
      _ = (channelFirstThreeForwardEdge hN route w t).1.1.1 :=
        congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
      _ = t.1 := channelFirstThreeForwardEdge_stage hN route w t
  have hst : s = t := Fin.ext hstage
  subst t
  by_cases hs : s.1 < n
  · have hzw :
        (z, (⟨s.1, by omega⟩ : Fin n)) =
          (w, (⟨s.1, by omega⟩ : Fin n)) :=
      channelFirstForwardEdge_injective hN route hroute (by
        simpa [channelFirstThreeForwardEdge, hs] using h)
    have hpack : z = w := congrArg
      (fun q : ((Fin n → Bool) × Fin 2) × Fin n => q.1) hzw
    exact Prod.ext hpack rfl
  · have hzw :
        (z, (⟨s.1 - n, by omega⟩ : Fin (2 * n))) =
          (w, (⟨s.1 - n, by omega⟩ : Fin (2 * n))) :=
      channelBenesMiddleForwardEdge_injective hN route hroute (by
        simpa [channelFirstThreeForwardEdge, hs] using h)
    have hpack : z = w := congrArg
      (fun q : ((Fin n → Bool) × Fin 2) × Fin (2 * n) => q.1) hzw
    exact Prod.ext hpack rfl

/-- Consecutive edges of a packet in the first `3n` layers form a walk in the wrapped graph. -/
theorem channelFirstThreeForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (3 * n))
    (hs : s.1 + 1 < 3 * n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (channelFirstThreeForwardEdge hN route z s) =
      (channelFirstThreeForwardEdge hN route z ⟨s.1 + 1, hs⟩).1 := by
  let next : Fin (3 * n) := ⟨s.1 + 1, hs⟩
  by_cases hfirst : s.1 < n
  · by_cases hnext : s.1 + 1 < n
    · have htarget := channelFirstForwardEdge_target hN route z
        ⟨s.1, by omega⟩ hnext
      have hcurrent : channelFirstThreeForwardEdge hN route z s =
          channelFirstForwardEdge hN route z ⟨s.1, by omega⟩ := by
        simp [channelFirstThreeForwardEdge, hfirst]
      have hnextEdge : channelFirstThreeForwardEdge hN route z next =
          channelFirstForwardEdge hN route z ⟨s.1 + 1, by omega⟩ := by
        simp [channelFirstThreeForwardEdge, next, hnext]
      rw [hcurrent, hnextEdge]
      exact htarget
    · have hlast : s.1 = n - 1 := by omega
      have hnext_val : s.1 + 1 = n := by omega
      have hboundary := channelFirstForwardEdge_final_target_eq_middle_source
        hN route z
      have hcurrent : channelFirstThreeForwardEdge hN route z s =
          channelFirstForwardEdge hN route z ⟨n - 1, by omega⟩ := by
        simp [channelFirstThreeForwardEdge, hlast, hN]
      have hnextEdge : channelFirstThreeForwardEdge hN route z next =
          channelBenesMiddleForwardEdge hN route z ⟨0, by omega⟩ := by
        simp [channelFirstThreeForwardEdge, next, hnext_val]
      rw [hcurrent, hnextEdge]
      exact hboundary
  · have hnext : ¬ s.1 + 1 < n := by omega
    have hlocal : s.1 - n + 1 < 2 * n := by omega
    have htarget := channelBenesMiddleForwardEdge_target hN route z
      ⟨s.1 - n, by omega⟩ hlocal
    have hcurrent : channelFirstThreeForwardEdge hN route z s =
        channelBenesMiddleForwardEdge hN route z ⟨s.1 - n, by omega⟩ := by
      simp [channelFirstThreeForwardEdge, hfirst]
    have hnextEdge : channelFirstThreeForwardEdge hN route z next =
        channelBenesMiddleForwardEdge hN route z
          ⟨s.1 - n + 1, hlocal⟩ := by
      simp [channelFirstThreeForwardEdge, next, hnext]
      congr 2
      omega
    rw [hcurrent, hnextEdge]
    exact htarget

end

end
end PCP.BGHSV04
