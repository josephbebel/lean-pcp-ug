import UniqueGames.LongCodeMOO.Invariance.Paper
import UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Invariance.Primitive

Compatibility imports for primitive witness-level uniform-`q` MOO invariance.

Alongside `UniqueGames.LongCodeMOO.Invariance.Paper`, this module exposes the primitive
interface defined in `UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic`:

* a Gaussian witness `s`;
* the exact paper error scale;
* the bounded-third-derivative test-function estimate against that witness.

Separate realization laws for the witness mean and witness noise stability are handled in
`UniqueGames.LongCodeMOO.Invariance.Assembly`.
-/

/-!
This compatibility module preserves its import path without redeclaring the constants from
`UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic`.
-/
