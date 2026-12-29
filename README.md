> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-162020-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 162020 (`google-deepmind/formal-conjectures#12777`: does a `2n x 2n` square have the most domino tilings among all grid regions with area `4n^2`?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow162020`)

Zero imports, zero `sorry`, zero `native_decide`, zero `set_option`. `rect_2x8_eq_34` uses **0 axioms** and the remaining 7 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:

- `adj_opposite_color` (std-3): adjacent grid cells have opposite checkerboard colors.
- `tiling_even_card` (std-3): any domino tiling covers `2 * T.length` cell slots.
- `tiling_checkerboard_balance` (std-3): any list of valid dominoes covers equal numbers of black and white cells.
- `rect2TilingCount_eq_fib` (std-3): exact Fibonacci tiling count `T(m) = F_{m+1}` for all `2 x m` rectangles.
- `rect_2x2_eq_2` (std-3): the `2 x 2` square has `2` domino tilings.
- `rect_2x8_eq_34` (**`0` axioms**): the `2 x 8` rectangle has `34 = F_9` domino tilings.
- `rect_4x4_eq_36` (std-3): the `4 x 4` square has `36` domino tilings.
- `square_4x4_beats_2x8` (std-3): `36 > 34`, matching the FC#12777 remark.

Note on docstrings: lines 23 and 154 describe all three counts as `0 axioms`, whereas `rect_2x8_eq_34` uses `0` axioms and `rect_2x2_eq_2` / `rect_4x4_eq_36` depend on `[propext, Classical.choice, Quot.sound]`. Lines 164-171 contain trailing `#print axioms` statements. The `.lean` file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `MO162020.lean` (`174` lines, `7,008` bytes, SHA256 `7ba5c28a636f6004e60db59d15add8ba5732641379f82ce0088257c7cba364db`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO162020.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjecture (maximality of the `2n x 2n` square among all area-`4n^2` regions for every `n`) remains open.
