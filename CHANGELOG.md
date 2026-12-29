# Changelog

## 2026-12-29

- Initial public release of `MO162020.lean` (standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 162020 / `google-deepmind/formal-conjectures#12777`).
- Verified 8 headline theorems (`rect_2x8_eq_34` with 0 axioms, 7 strictly `[propext, Classical.choice, Quot.sound]`), including `tiling_checkerboard_balance`, `rect2TilingCount_eq_fib`, `rect_2x2_eq_2`, `rect_4x4_eq_36`, and `square_4x4_beats_2x8`.
- Documented benign docstring note (lines 23/154 vs actual std-3 axioms on `rect_2x2_eq_2`/`rect_4x4_eq_36`) while preserving the audited `.lean` file byte-for-byte.
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.
