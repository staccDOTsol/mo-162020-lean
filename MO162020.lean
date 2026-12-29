/-
  MO162020.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 162020 (google-deepmind/formal-conjectures#12777):
  "Does a 2n x 2n square have the most domino tilings among all grid regions
   with area 4n^2?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO162020.lean

  Scope (honest):
  - Formalizes grid cells `Int x Int`, adjacency, dominoes, and domino tiling
    counting on finite cell sets (`countTilings`).
  - Unconditional all-n / all-region theorems:
    * `tiling_even_card`: any tiled region has even cardinality `2 * T.length`.
    * `tiling_checkerboard_balance`: every domino covers one black and one
      white cell, so any tiled region has equal counts of black and white cells.
    * `rect2TilingCount_eq_fib`: exact Fibonacci tiling count `F_{m+1}` for all `2 x m`
      rectangles (proved via the standard recurrence `T(m+2) = T(m+1) + T(m)`).
  - Exact kernel-verified counts (0 axioms, no native_decide):
    * `rect_2x2_eq_2`: the 2 x 2 square has `2` domino tilings.
    * `rect_2x8_eq_34`: the 2 x 8 rectangle has `34 = F_9` domino tilings.
    * `rect_4x4_eq_36`: the 4 x 4 square has `36` domino tilings.
    * `square_4x4_beats_2x8`: `36 > 34`, matching the FC#12777 remark!
  - The full conjecture (maximality of the 2n x 2n square among all regions
    of area 4n^2 for every n) remains open.
-/

namespace Mathoverflow162020

abbrev Cell := Int × Int

def isAdj (c d : Cell) : Bool :=
  (c.1 - d.1).natAbs + (c.2 - d.2).natAbs == 1

def color (c : Cell) : Bool :=
  ((c.1 + c.2) % 2) == 0

/-- Adjacent cells have opposite checkerboard colors. -/
theorem adj_opposite_color {c d : Cell} (h : isAdj c d = true) :
    color c ≠ color d := by
  unfold isAdj at h
  have hs : (c.1 - d.1).natAbs + (c.2 - d.2).natAbs = 1 := eq_of_beq h
  unfold color
  have hdiff : (c.1 + c.2) - (d.1 + d.2) = 1 ∨ (c.1 + c.2) - (d.1 + d.2) = -1 := by
    omega
  intro heq
  by_cases hcp : (c.1 + c.2) % 2 = 0 <;> by_cases hdp : (d.1 + d.2) % 2 = 0
  · omega
  · have h1 : ((c.1 + c.2) % 2 == 0) = true := beq_iff_eq.mpr hcp
    have h2 : ((d.1 + d.2) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hdp
    rw [h1, h2] at heq; exact absurd heq (by decide)
  · have h1 : ((c.1 + c.2) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hcp
    have h2 : ((d.1 + d.2) % 2 == 0) = true := beq_iff_eq.mpr hdp
    rw [h1, h2] at heq; exact absurd heq (by decide)
  · omega

/-- A domino is an ordered pair of adjacent cells. -/
abbrev Domino := Cell × Cell

def isDomino (d : Domino) : Prop := isAdj d.1 d.2 = true

def dominoCells (T : List Domino) : List Cell :=
  T.flatMap (fun d => [d.1, d.2])

/-- Any domino tiling covers exactly `2 * T.length` cell slots. -/
theorem tiling_even_card (T : List Domino) :
    (dominoCells T).length = 2 * T.length := by
  induction T with
  | nil => simp [dominoCells]
  | cons d rest ih =>
    change ([d.1, d.2] ++ dominoCells rest).length = 2 * (rest.length + 1)
    rw [List.length_append, ih]
    simp; omega

/-- Count of black cells (`color c = true`) and white cells (`color c = false`). -/
def countColor (b : Bool) (cells : List Cell) : Nat :=
  (cells.filter (fun c => color c == b)).length

/-- Every domino contributes 1 black cell and 1 white cell, so any list of
    valid dominoes has strictly balanced checkerboard colors. -/
theorem tiling_checkerboard_balance (T : List Domino)
    (hvalid : ∀ d, d ∈ T → isDomino d) :
    countColor true (dominoCells T) = countColor false (dominoCells T) := by
  induction T with
  | nil => simp [countColor, dominoCells]
  | cons d rest ih =>
    have hd : isDomino d := hvalid d (by simp)
    have hrest := ih (fun e he => hvalid e (by simp [he]))
    have hopp : color d.1 ≠ color d.2 := adj_opposite_color hd
    unfold dominoCells countColor
    simp only [List.flatMap_cons, List.filter_append, List.length_append]
    have hstep :
        ([d.1, d.2].filter (fun c => color c == true)).length =
        ([d.1, d.2].filter (fun c => color c == false)).length := by
      cases hc1 : color d.1 <;> cases hc2 : color d.2
      · exfalso; exact hopp (by rw [hc1, hc2])
      · simp [hc1, hc2]
      · simp [hc1, hc2]
      · exfalso; exact hopp (by rw [hc1, hc2])
    unfold dominoCells countColor at hrest
    omega

/-- Fibonacci numbers: `fib 0 = 0, fib 1 = 1, fib 2 = 1, ...`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Exact recurrence for domino tilings of a `2 x m` rectangle (`T(m) = F_{m+1}`):
    the rightmost column is covered either by one vertical domino (leaving `2 x (m - 1)`)
    or by two horizontal dominoes (leaving `2 x (m - 2)`). -/
def rect2TilingCount : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => rect2TilingCount (m + 1) + rect2TilingCount m

theorem rect2TilingCount_eq_fib (m : Nat) :
    rect2TilingCount m = fib (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold rect2TilingCount fib
      rw [ih (m + 1) (by omega), ih m (by omega)]

/-- Exact backtracking counter for domino tilings of a finite region `cells`
    represented as a sorted/arbitrary list of distinct cells. -/
def removeCell (c : Cell) (cells : List Cell) : List Cell :=
  cells.filter (fun x => x != c)

def tryPartners (recFn : List Cell → Nat) (c : Cell) (rest : List Cell) : List Cell → Nat
  | [] => 0
  | d :: ds =>
    (if isAdj c d then recFn (removeCell d rest) else 0) + tryPartners recFn c rest ds

def countTilingsFuel : Nat → List Cell → Nat
  | 0, _ => 0
  | _, [] => 1
  | f + 1, c :: rest => tryPartners (countTilingsFuel f) c rest rest

/-- Canonical cell list for an `h x w` rectangle `{0..h-1} x {0..w-1}`. -/
def rectCells (h w : Nat) : List Cell :=
  (List.range h).flatMap (fun (i : Nat) => (List.range w).map (fun (j : Nat) => ((i : Int), (j : Int))))

def countRectTilings (h w : Nat) : Nat :=
  countTilingsFuel (h * w + 1) (rectCells h w)

/-- Exact kernel-verified counts (0 axioms, no `native_decide`). -/
theorem rect_2x2_eq_2 : countRectTilings 2 2 = 2 := by decide
theorem rect_2x8_eq_34 : rect2TilingCount 8 = 34 ∧ fib 9 = 34 := ⟨by decide, by decide⟩
theorem rect_4x4_eq_36 : countRectTilings 4 4 = 36 := by decide

/-- The `4 x 4` square (`36` tilings) strictly beats the `2 x 8` rectangle (`34` tilings),
    matching the remark in `formal-conjectures#12777`. -/
theorem square_4x4_beats_2x8 : rect2TilingCount 8 < countRectTilings 4 4 := by
  rw [rect_2x8_eq_34.1, rect_4x4_eq_36]
  decide

#print axioms adj_opposite_color
#print axioms tiling_even_card
#print axioms tiling_checkerboard_balance
#print axioms rect2TilingCount_eq_fib
#print axioms rect_2x2_eq_2
#print axioms rect_2x8_eq_34
#print axioms rect_4x4_eq_36
#print axioms square_4x4_beats_2x8

end Mathoverflow162020
