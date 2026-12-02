import UniqueGames.DKKMS.Weighted.Encoding

/-!
# The constraint table's flat index

The encoding of a `MultWeightedGame` contains its constraint table `accBits`, a `List.ofFn` over
`Fin (nE * (sA * sB))` composed with two `finProdFinEquiv`s.  `PackInputs` describes this list
in the store word by word (`valBN` its length and `valBB` its `j`-th bit), and the program that
writes it runs a triple loop over `e`, `σ`, `σ'`.

This file computes the flat index that loop produces:

```
accBits.length = nE * (sA * sB)
accBits[σ' + sB·σ + sA·sB·e] = acc e σ σ'
```

The innermost counter is `σ'`, followed by `σ` and `e`, with each stride the product of the
inner dimensions.  These identities express the constraint-table address arithmetically in
the loop counters, for the writes made with `emitBandStoreCmd`.

The `getD` form `accBits_getD` carries no bound and is the one to rewrite with;
`accBits_getElem` is the same fact in the `getElem` form used by `PackInputs`, and `accIndex_lt`
is the bound it needs.
-/

noncomputable section

namespace UniqueGames.DKKMS

namespace MultWeightedGame

variable (Q : MultWeightedGame)

/-! ## §1  Length and index -/

@[simp] theorem accBits_length : Q.accBits.length = Q.nE * (Q.sA * Q.sB) := by
  simp [accBits]

/-- **The flat index of a constraint entry.**  `finProdFinEquiv` twice, computed: innermost `σ'`,
stride `sB` for `σ`, stride `sA · sB` for `e`. -/
theorem accIndex_val (e : Fin Q.nE) (σ : Fin Q.sA) (σ' : Fin Q.sB) :
    ((finProdFinEquiv (e, finProdFinEquiv (σ, σ'))
        : Fin (Q.nE * (Q.sA * Q.sB))) : ℕ)
      = (σ' : ℕ) + Q.sB * (σ : ℕ) + Q.sA * Q.sB * (e : ℕ) := rfl

/-- **The flat index is in range**, as needed to index `accBits` with `getElem`. -/
theorem accIndex_lt (e : Fin Q.nE) (σ : Fin Q.sA) (σ' : Fin Q.sB) :
    (σ' : ℕ) + Q.sB * (σ : ℕ) + Q.sA * Q.sB * (e : ℕ) < Q.accBits.length := by
  rw [accBits_length, ← accIndex_val Q e σ σ']
  exact (finProdFinEquiv (e, finProdFinEquiv (σ, σ'))).2

/-! ## §2  The bit at that index -/

/-- **The constraint table, at the index a triple loop computes.**  Stated with `getD` so that it
carries no range hypothesis and can be rewritten with anywhere. -/
theorem accBits_getD (e : Fin Q.nE) (σ : Fin Q.sA) (σ' : Fin Q.sB) :
    Q.accBits.getD ((σ' : ℕ) + Q.sB * (σ : ℕ) + Q.sA * Q.sB * (e : ℕ)) false
      = Q.acc e σ σ' := by
  have hb : bitAt Q.accBits
      ((finProdFinEquiv (e, finProdFinEquiv (σ, σ'))
        : Fin (Q.nE * (Q.sA * Q.sB))) : ℕ) = Q.acc e σ σ' :=
    congrFun (congrFun (congrFun Q.decodeAcc_accBits e) σ) σ'
  rw [accIndex_val] at hb
  exact hb

/-- The same, in the `getElem` form used by `PackInputs`. -/
theorem accBits_getElem (e : Fin Q.nE) (σ : Fin Q.sA) (σ' : Fin Q.sB) :
    Q.accBits[(σ' : ℕ) + Q.sB * (σ : ℕ) + Q.sA * Q.sB * (e : ℕ)]'(accIndex_lt Q e σ σ')
      = Q.acc e σ σ' := by
  rw [← accBits_getD Q e σ σ', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (accIndex_lt Q e σ σ'), Option.getD_some]

end MultWeightedGame

end UniqueGames.DKKMS

end
