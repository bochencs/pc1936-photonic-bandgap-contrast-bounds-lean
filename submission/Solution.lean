import Mathlib

namespace PC001936

open MeasureTheory
open scoped BigOperators

noncomputable section

abbrev Coordinates := Fin 3 → ℝ
abbrev Mode := Fin 3 → ℤ
abbrev Amplitude := Fin 3 → ℂ
abbrev FourierField := Mode →₀ Amplitude

/-- Fractional coordinates in a direct primitive cell. -/
def unitCell : Set Coordinates := Set.Icc 0 1

/-- A primitive reciprocal cell in fractional coordinates. Opposite faces represent
the same quasimomenta. -/
def reciprocalCell : Set Coordinates :=
  Set.Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))

/-- Cartesian wavevector for the body-centred cubic lattice with conventional side one,
in units omitting the factor `2π`. -/
def wavevector (k : Coordinates) (m : Mode) : Amplitude :=
  let q : Coordinates := fun i => k i + (m i : ℝ)
  ![(q 1 + q 2 : ℝ), (q 0 + q 2 : ℝ), (q 0 + q 1 : ℝ)]

def modeDivergence (k : Coordinates) (m : Mode) : FourierField →ₗ[ℂ] ℂ :=
  (∑ i : Fin 3, wavevector k m i • LinearMap.proj i).comp (Finsupp.lapply m)

def transverse (k : Coordinates) : Submodule ℂ FourierField :=
  ⨅ m, LinearMap.ker (modeDivergence k m)

def planeWave (m : Mode) (x : Coordinates) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, (m i : ℂ) * (x i : ℂ))

/-- Periodic envelope of the Bloch curl in units of `2π i`. -/
def blochCurl (k : Coordinates) (h : FourierField) (x : Coordinates) : Amplitude :=
  h.sum fun m a => planeWave m x • crossProduct (wavevector k m) a

def normSquared (a : Amplitude) : ℝ := ∑ i, Complex.normSq (a i)

def rayleigh (ε : Coordinates → ℝ) (k : Coordinates) (h : FourierField) : ℝ :=
  (∫ x in unitCell, (ε x)⁻¹ * normSquared (blochCurl k h x)) /
    h.sum (fun _ a => normSquared a)

/-- The `j`-th transverse min–max value, using all finite Fourier sums as a form core. -/
def minMax (ε : Coordinates → ℝ) (k : Coordinates) (j : ℕ) : ℝ :=
  sInf {a | ∃ S : Submodule ℂ FourierField,
    S ≤ transverse k ∧ Module.Finite ℂ S ∧ Module.finrank ℂ S = j ∧
      a = sSup (rayleigh ε k '' {h | h ∈ S ∧ h ≠ 0})}

/-- One-based Bloch frequencies. At Γ the zero-wavevector constant fields give three
zero modes in the form. Shifting the index by one counts two zero branches there. -/
def bandFrequency (ε : Coordinates → ℝ) (j : ℕ) (k : Coordinates) : ℝ :=
  Real.sqrt (minMax ε k (if k = 0 then j + 1 else j))

def PermittivityWithin (ε : Coordinates → ℝ) (c : ℝ) : Prop :=
  1 ≤ c ∧ AEMeasurable ε (volume.restrict unitCell) ∧
    ∀ᵐ x ∂volume.restrict unitCell, 1 ≤ ε x ∧ ε x ≤ c

def HasCompleteGap (ε : Coordinates → ℝ) : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ lower < upper ∧
    (3 / 1000 : ℝ) ≤ 2 * (upper - lower) / (upper + lower) ∧
      ∀ k ∈ reciprocalCell,
        bandFrequency ε 136 k ≤ lower ∧ upper ≤ bandFrequency ε 137 k

/-- The exact index-contrast comparison bound for a 0.3% gap in Eq. (S6). -/
def emptyLatticeBound : ℝ :=
  (2003 / 1997 : ℝ) *
    (sSup (bandFrequency (fun _ => 1) 136 '' reciprocalCell) /
      sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell))

end

end PC001936

set_option maxRecDepth 50000

namespace PC001936Cert

/-! ## Certificate 1: Empty-lattice BoxTrees (pure Nat kernel reflection) -/

inductive BoxTree where
  | empty : BoxTree
  | leaf : BoxTree
  | split : Fin 3 → BoxTree → BoxTree → BoxTree

def minDistSq (lo hi c : ℕ) : ℕ :=
  if c ≤ lo then (lo - c) * (lo - c)
  else if hi ≤ c then (c - hi) * (c - hi)
  else 0

def maxDistSq (lo hi c : ℕ) : ℕ :=
  let d1 := if c ≤ lo then lo - c else c - lo
  let d2 := if c ≤ hi then hi - c else c - hi
  max (d1 * d1) (d2 * d2)

def absDiffNat (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

def pts16Nat : List (ℕ × ℕ × ℕ) :=
[
  (0, 4, 4), (1, 2, 3), (1, 2, 5), (1, 3, 2), (1, 3, 4), (1, 3, 6), (1, 4, 3), (1, 4, 5), (1, 5, 2),
  (1, 5, 4), (1, 5, 6), (1, 6, 3), (1, 6, 5), (2, 1, 3), (2, 1, 5), (2, 2, 2), (2, 2, 4), (2, 2, 6),
  (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 3, 7), (2, 4, 2), (2, 4, 4), (2, 4, 6), (2, 5, 1), (2, 5, 3),
  (2, 5, 5), (2, 5, 7), (2, 6, 2), (2, 6, 4), (2, 6, 6), (2, 7, 3), (2, 7, 5), (3, 1, 2), (3, 1, 4),
  (3, 1, 6), (3, 2, 1), (3, 2, 3), (3, 2, 5), (3, 2, 7), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 4, 1),
  (3, 4, 3), (3, 4, 5), (3, 4, 7), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 6, 1), (3, 6, 3), (3, 6, 5),
  (3, 6, 7), (3, 7, 2), (3, 7, 4), (3, 7, 6), (4, 0, 4), (4, 1, 3), (4, 1, 5), (4, 2, 2), (4, 2, 4),
  (4, 2, 6), (4, 3, 1), (4, 3, 3), (4, 3, 5), (4, 3, 7), (4, 4, 0), (4, 4, 2), (4, 4, 4), (4, 4, 6),
  (4, 4, 8), (4, 5, 1), (4, 5, 3), (4, 5, 5), (4, 5, 7), (4, 6, 2), (4, 6, 4), (4, 6, 6), (4, 7, 3),
  (4, 7, 5), (4, 8, 4), (5, 1, 2), (5, 1, 4), (5, 1, 6), (5, 2, 1), (5, 2, 3), (5, 2, 5), (5, 2, 7),
  (5, 3, 2), (5, 3, 4), (5, 3, 6), (5, 4, 1), (5, 4, 3), (5, 4, 5), (5, 4, 7), (5, 5, 2), (5, 5, 4),
  (5, 5, 6), (5, 6, 1), (5, 6, 3), (5, 6, 5), (5, 6, 7), (5, 7, 2), (5, 7, 4), (5, 7, 6), (6, 1, 3),
  (6, 1, 5), (6, 2, 2), (6, 2, 4), (6, 2, 6), (6, 3, 1), (6, 3, 3), (6, 3, 5), (6, 3, 7), (6, 4, 2),
  (6, 4, 4), (6, 4, 6), (6, 5, 1), (6, 5, 3), (6, 5, 5), (6, 5, 7), (6, 6, 2), (6, 6, 4), (6, 6, 6),
  (6, 7, 3), (6, 7, 5), (7, 2, 3), (7, 2, 5), (7, 3, 2), (7, 3, 4), (7, 3, 6), (7, 4, 3), (7, 4, 5),
  (7, 5, 2), (7, 5, 4), (7, 5, 6), (7, 6, 3), (7, 6, 5), (8, 4, 4)
]

theorem pts16Nat_nodup : pts16Nat.Nodup := by decide

theorem pts16Nat_sound :
    ∀ p ∈ pts16Nat, p.1 ≤ 8 ∧ p.2.1 ≤ 8 ∧ p.2.2 ≤ 8 ∧ (p.1 + p.2.1 + p.2.2) % 2 = 0 := by
  decide

theorem pts16Nat_complete :
    ∀ a : Fin 9, ∀ b : Fin 9, ∀ c : Fin 9,
      let da := absDiffNat a.val 4
      let db := absDiffNat b.val 4
      let dc := absDiffNat c.val 4
      (a.val + b.val + c.val) % 2 = 0 →
      da * da + db * db + dc * dc ≤ 16 →
      (a.val, b.val, c.val) ∈ pts16Nat := by
  decide

def checkUpperLeaf (x0 x1 y0 y1 z0 z1 : ℕ) : Bool :=
  (pts16Nat.countP fun (a, b, c) =>
    20 * (maxDistSq (x0 + a * 16) (x1 + a * 16) 64 +
          maxDistSq (y0 + b * 16) (y1 + b * 16) 64 +
          maxDistSq (z0 + c * 16) (z1 + c * 16) 64) ≤ 219 * 256) ≥ 68

def checkLowerLeaf (x0 x1 y0 y1 z0 z1 : ℕ) : Bool :=
  (pts16Nat.countP fun (a, b, c) =>
    2 * (minDistSq (x0 + a * 32) (x1 + a * 32) 128 +
         minDistSq (y0 + b * 32) (y1 + b * 32) 128 +
         minDistSq (z0 + c * 32) (z1 + c * 32) 128) < 19 * 1024) ≤ 68

def checkBoxTree (D : ℕ) (checkLeaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    BoxTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .empty, x0, x1, y0, y1, z0, _ => z0 > y1 || y0 > x1 || x0 + y0 > D
  | .leaf, x0, x1, y0, y1, z0, z1 => checkLeaf x0 x1 y0 y1 z0 z1
  | .split ax l r, x0, x1, y0, y1, z0, z1 =>
      match ax with
      | ⟨0, _⟩ =>
          let xm := (x0 + x1) / 2
          2 * xm == x0 + x1 &&
          checkBoxTree D checkLeaf l x0 xm y0 y1 z0 z1 &&
          checkBoxTree D checkLeaf r xm x1 y0 y1 z0 z1
      | ⟨1, _⟩ =>
          let ym := (y0 + y1) / 2
          2 * ym == y0 + y1 &&
          checkBoxTree D checkLeaf l x0 x1 y0 ym z0 z1 &&
          checkBoxTree D checkLeaf r x0 x1 ym y1 z0 z1
      | ⟨2, _⟩ =>
          let zm := (z0 + z1) / 2
          2 * zm == z0 + z1 &&
          checkBoxTree D checkLeaf l x0 x1 y0 y1 z0 zm &&
          checkBoxTree D checkLeaf r x0 x1 y0 y1 zm z1

def upperTree : BoxTree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 0 .leaf (.split 1 .leaf (.split 2 .leaf .leaf))) (.split 0 (.split 1 .empty .leaf) (.split 1 .empty (.split 2 .leaf .empty)))) (.split 2 (.split 0 .empty (.split 1 (.split 2 .leaf .leaf) .empty)) (.split 0 .empty (.split 1 (.split 2 (.split 0 .empty (.split 1 (.split 2 .leaf .leaf) .empty)) (.split 0 .empty .leaf)) .empty)))) (.split 1 (.split 2 (.split 0 (.split 1 .leaf (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf (.split 0 (.split 1 .leaf (.split 2 .leaf .leaf)) .leaf)))) (.split 0 (.split 1 .empty (.split 2 (.split 0 (.split 1 .empty (.split 2 .leaf .empty)) (.split 1 .empty .leaf)) .empty)) (.split 1 .empty (.split 2 (.split 0 .leaf .leaf) .empty)))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf (.split 0 (.split 1 .leaf (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) .leaf))) (.split 2 .leaf (.split 0 .empty .leaf))) (.split 1 (.split 2 .leaf (.split 0 .leaf .leaf)) (.split 2 .leaf .leaf))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (.split 0 (.split 1 .empty .leaf) (.split 1 .empty (.split 2 .leaf .empty)))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) .leaf) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) .leaf)) (.split 1 (.split 2 (.split 0 .leaf (.split 1 .leaf .leaf)) (.split 0 (.split 1 .empty .leaf) (.split 1 .empty (.split 2 .leaf .empty)))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) .empty) .empty) (.split 0 (.split 1 (.split 2 .leaf .leaf) .empty) .empty)))))

def lowerTree : BoxTree :=
  (.split 0 (.split 0 (.split 1 (.split 2 .leaf (.split 0 (.split 1 .empty .leaf) (.split 1 .empty .leaf))) (.split 2 (.split 0 .empty (.split 1 .leaf .empty)) (.split 0 .empty .leaf))) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 1 .empty .leaf) (.split 1 .empty .leaf))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 1 .leaf (.split 2 .leaf (.split 0 .empty (.split 1 (.split 2 .leaf (.split 0 .empty .leaf)) .empty)))) (.split 1 (.split 2 .leaf (.split 0 (.split 1 .empty (.split 2 .leaf .empty)) (.split 1 .empty (.split 2 (.split 0 .leaf .leaf) .empty)))) (.split 2 (.split 0 (.split 1 .leaf (.split 2 .leaf (.split 0 .empty .leaf))) (.split 1 (.split 2 .leaf (.split 0 .leaf .leaf)) (.split 2 .leaf (.split 0 (.split 1 .leaf .leaf) .leaf)))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 .leaf .leaf) .leaf) .leaf) .leaf) .leaf))))))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 .leaf (.split 2 .leaf .leaf)) (.split 1 .leaf (.split 2 .leaf .leaf))) (.split 0 (.split 1 .empty (.split 2 .leaf .empty)) (.split 1 .empty (.split 2 .leaf .empty)))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 (.split 0 .leaf (.split 1 (.split 2 .leaf .leaf) .leaf)) (.split 0 .leaf .leaf))) (.split 1 (.split 2 (.split 0 .leaf .leaf) .leaf) (.split 2 .leaf .leaf))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 .leaf .leaf) .leaf) (.split 0 (.split 1 .empty (.split 2 .leaf .empty)) (.split 1 .empty (.split 2 .leaf .empty)))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) .leaf)) (.split 1 (.split 2 .leaf (.split 0 .leaf .leaf)) (.split 2 (.split 0 .leaf .empty) (.split 0 (.split 1 (.split 2 .leaf .leaf) .empty) .empty)))))) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (.split 0 (.split 1 .empty (.split 2 .leaf .empty)) (.split 1 .empty .leaf))) (.split 2 (.split 0 (.split 1 (.split 2 .leaf .leaf) .empty) .empty) (.split 0 (.split 1 (.split 2 .leaf .leaf) .empty) .empty)))))

theorem upperTree_ok : checkBoxTree 16 checkUpperLeaf upperTree 0 16 0 8 0 8 = true := rfl
theorem lowerTree_ok : checkBoxTree 32 checkLowerLeaf lowerTree 0 32 0 16 0 16 = true := rfl

/-! ## Certificate 2: Pure-Nat orbit-averaged off-diagonal certificates -/

/-- For shifted triple `g = (g₀+4, g₁+4, g₂+4)`, `13*(g-4) + (4,4,3) = (13*g₀+4 - 52, 13*g₁+4 - 52, 13*g₂+3 - 52)`. -/
def dScaledLNat (g : ℕ × ℕ × ℕ) : ℕ :=
  let d0 := absDiffNat (13 * g.1 + 4) 52
  let d1 := absDiffNat (13 * g.2.1 + 4) 52
  let d2 := absDiffNat (13 * g.2.2 + 3) 52
  d0 * d0 + d1 * d1 + d2 * d2

/-- For shifted triple `g = (g₀+4, g₁+4, g₂+4)`, `5*(g-4) + (2,2,2) = (5*g₀+2 - 20, ...)`. -/
def dScaledUNat (g : ℕ × ℕ × ℕ) : ℕ :=
  let d0 := absDiffNat (5 * g.1 + 2) 20
  let d1 := absDiffNat (5 * g.2.1 + 2) 20
  let d2 := absDiffNat (5 * g.2.2 + 2) 20
  d0 * d0 + d1 * d1 + d2 * d2

def modesSkipLNat : List (ℕ × ℕ × ℕ) :=
[
  (1, 3, 4), (1, 4, 3), (1, 4, 5), (1, 5, 4), (2, 2, 2), (2, 2, 4), (2, 3, 3), (2, 3, 5), (2, 4, 2),
  (2, 4, 4), (2, 4, 6), (2, 5, 3), (2, 5, 5), (2, 6, 4), (3, 1, 4), (3, 2, 3), (3, 2, 5), (3, 3, 2),
  (3, 3, 4), (3, 3, 6), (3, 4, 1), (3, 4, 3), (3, 4, 5), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 6, 3),
  (3, 6, 5), (4, 1, 3), (4, 1, 5), (4, 2, 2), (4, 2, 4), (4, 2, 6), (4, 3, 1), (4, 3, 3), (4, 3, 5),
  (4, 4, 2), (4, 4, 4), (4, 4, 6), (4, 5, 1), (4, 5, 3), (4, 5, 5), (4, 6, 2), (4, 6, 4), (5, 1, 4),
  (5, 2, 3), (5, 2, 5), (5, 3, 2), (5, 3, 4), (5, 3, 6), (5, 4, 1), (5, 4, 3), (5, 4, 5), (5, 5, 2),
  (5, 5, 4), (5, 5, 6), (5, 6, 3), (5, 6, 5), (6, 2, 4), (6, 3, 3), (6, 3, 5), (6, 4, 2), (6, 4, 4),
  (6, 5, 3), (6, 5, 5)
]

def modesKeepLNat : List (ℕ × ℕ × ℕ) :=
[
  (0, 3, 3), (0, 4, 4), (1, 1, 4), (1, 2, 3), (1, 2, 5), (1, 3, 2), (1, 3, 6), (1, 5, 2), (1, 5, 6),
  (1, 6, 3), (1, 6, 5), (2, 1, 3), (2, 1, 5), (2, 2, 6), (2, 3, 1), (2, 3, 7), (2, 5, 1), (2, 6, 2),
  (2, 6, 6), (2, 7, 3), (3, 0, 3), (3, 1, 2), (3, 1, 6), (3, 2, 1), (3, 2, 7), (3, 4, 7), (3, 6, 1),
  (3, 7, 2), (3, 7, 4), (4, 0, 4), (4, 3, 7), (4, 4, 0), (4, 5, 7), (4, 6, 6), (4, 7, 3), (4, 7, 5),
  (5, 1, 2), (5, 1, 6), (5, 2, 1), (5, 4, 7), (5, 6, 1), (5, 7, 4), (6, 1, 3), (6, 1, 5), (6, 2, 2),
  (6, 2, 6), (6, 3, 1), (6, 4, 6), (6, 5, 1), (6, 6, 2), (6, 6, 4), (7, 2, 3), (7, 3, 2), (7, 3, 4),
  (7, 4, 3), (7, 4, 5), (7, 5, 4)
]

def modesTrialUNat : List (ℕ × ℕ × ℕ) :=
[
  (1, 2, 3), (1, 3, 2), (1, 3, 4), (1, 4, 3), (1, 4, 5), (1, 5, 4), (2, 1, 3), (2, 2, 2), (2, 2, 4),
  (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 4, 2), (2, 4, 4), (2, 4, 6), (2, 5, 3), (2, 5, 5), (2, 6, 4),
  (3, 1, 2), (3, 1, 4), (3, 2, 1), (3, 2, 3), (3, 2, 5), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 4, 1),
  (3, 4, 3), (3, 4, 5), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 6, 3), (3, 6, 5), (4, 1, 3), (4, 1, 5),
  (4, 2, 2), (4, 2, 4), (4, 2, 6), (4, 3, 1), (4, 3, 3), (4, 3, 5), (4, 4, 2), (4, 4, 4), (4, 4, 6),
  (4, 5, 1), (4, 5, 3), (4, 5, 5), (4, 6, 2), (4, 6, 4), (5, 1, 4), (5, 2, 3), (5, 2, 5), (5, 3, 2),
  (5, 3, 4), (5, 3, 6), (5, 4, 1), (5, 4, 3), (5, 4, 5), (5, 5, 2), (5, 5, 4), (5, 5, 6), (5, 6, 3),
  (5, 6, 5), (6, 2, 4), (6, 3, 3), (6, 3, 5), (6, 4, 2), (6, 4, 4), (6, 5, 3), (6, 5, 5)
]

def modesKeepUNat : List (ℕ × ℕ × ℕ) :=
[
  (1, 2, 3), (1, 3, 2), (1, 3, 4), (1, 4, 3), (1, 4, 5), (1, 5, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1),
  (2, 4, 6), (2, 6, 4), (3, 1, 2), (3, 1, 4), (3, 2, 1), (3, 4, 1), (3, 5, 6), (3, 6, 5), (4, 1, 3),
  (4, 1, 5), (4, 2, 6), (4, 3, 1), (4, 5, 1), (4, 6, 2), (5, 1, 4), (5, 3, 6), (5, 4, 1), (5, 5, 6),
  (5, 6, 3), (5, 6, 5), (6, 2, 4), (6, 3, 5), (6, 4, 2), (6, 5, 3), (6, 5, 5)
]

theorem modes_props_ok :
    modesSkipLNat.length = 65 ∧ modesSkipLNat.Nodup ∧
    modesKeepLNat.length = 57 ∧ modesKeepLNat.Nodup ∧
    modesTrialUNat.length = 71 ∧ modesTrialUNat.Nodup ∧
    modesKeepUNat.length = 34 ∧ modesKeepUNat.Nodup := by decide

theorem modes_complete :
    ∀ a : Fin 9, ∀ b : Fin 9, ∀ c : Fin 9,
      let g := (a.val, b.val, c.val)
      (a.val + b.val + c.val) % 2 = 0 →
      (dScaledLNat g < 1757 ↔ g ∈ modesSkipLNat) ∧
      ((1757 ≤ dScaledLNat g ∧ dScaledLNat g < 2537) ↔ g ∈ modesKeepLNat) ∧
      (dScaledUNat g ≤ 242 ↔ g ∈ modesTrialUNat) ∧
      ((162 < dScaledUNat g ∧ dScaledUNat g ≤ 242) ↔ g ∈ modesKeepUNat) := by decide

def bL : ℕ → ℕ × ℕ
  | 1757 => (648341, 506385) | 1809 => (264066, 294402) | 1835 => (209019, 199956)
  | 1861 => (182153, 154588) | 1913 => (132492, 98608)  | 1939 => (113020, 80969)
  | 1965 => (95134, 67131)   | 2043 => (63521, 42309)   | 2069 => (54400, 36492)
  | 2121 => (41851, 27729)   | 2147 => (37793, 24300)   | 2225 => (25983, 16256)
  | 2277 => (19603, 12174)   | 2329 => (14350, 8840)    | 2355 => (12085, 7403)
  | 2381 => (9950, 6079)     | 2433 => (6142, 3737)     | 2459 => (4439, 2697)
  | 2485 => (2863, 1733)     | _ => (0, 0)

def bU : ℕ → ℕ × ℕ
  | 182 => (8344, 15904)   | 192 => (14290, 26217) | 202 => (24112, 43956)
  | 212 => (38507, 67305)  | 222 => (63725, 103862) | 242 => (231097, 254873)
  | _ => (0, 0)

def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

def sortAbsDiffNat (g h : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  sort3 (absDiffNat g.1 h.1) (absDiffNat g.2.1 h.2.1) (absDiffNat g.2.2 h.2.2)

def stabCountSorted (q : ℕ × ℕ × ℕ) : ℕ :=
  let (a, b, c) := q
  let s0 := if a == 0 then 2 else 1
  let s1 := if b == 0 then 2 else 1
  let s2 := if c == 0 then 2 else 1
  let p := if a == b && b == c then 6 else if a == b || b == c then 2 else 1
  s0 * s1 * s2 * p

def orbitRepsL : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 3, 3), (0, 3, 5), (0, 4, 4), (0, 4, 6), (0, 5, 5), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 2, 3), (1, 2, 5), (1, 2, 7), (1, 3, 4), (1, 3, 6), (1, 4, 5), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 3), (2, 3, 5), (2, 4, 4), (2, 4, 6), (2, 5, 5), (3, 3, 4), (3, 3, 6), (3, 4, 5), (4, 4, 4)]

def orbitRepsU : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 2), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 2, 2), (0, 2, 4), (0, 3, 3), (0, 3, 5), (0, 4, 4), (1, 1, 2), (1, 1, 4), (1, 2, 3), (1, 2, 5), (1, 3, 4), (2, 2, 2), (2, 2, 4), (2, 3, 3), (2, 3, 5), (2, 4, 4), (3, 3, 4)]

def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

/-- Pure-Nat dot product squared of `(a0 - C, a1 - C, a2 - C)` and `(b0 - C, b1 - C, b2 - C)`:
    Using `(a - C)*(b - C) = (a*b + C*C) - (a + b)*C`. -/
def dotSqShifted (a0 a1 a2 b0 b1 b2 C : ℕ) : ℕ :=
  let pos := a0 * b0 + a1 * b1 + a2 * b2 + 3 * C * C
  let neg := (a0 + b0 + a1 + b1 + a2 + b2) * C
  let diff := absDiffNat pos neg
  diff * diff

def checkOneOrbit (modes : List (ℕ × ℕ × ℕ)) (scaleK k0 k1 k2 C : ℕ)
    (bTab : ℕ → ℕ × ℕ) (e0 e1 e2 : ℕ) (rep : ℕ × ℕ × ℕ) : Bool :=
  let stab := stabCountSorted rep
  let acc := modes.foldl (fun (acc : ℕ × ℕ × ℕ) g =>
    modes.foldl (fun (acc : ℕ × ℕ × ℕ) h =>
      if g == h then acc
      else if sortAbsDiffNat g h != rep then acc
      else
        let a0 := scaleK * g.1 + k0
        let a1 := scaleK * g.2.1 + k1
        let a2 := scaleK * g.2.2 + k2
        let b0 := scaleK * h.1 + k0
        let b1 := scaleK * h.2.1 + k1
        let b2 := scaleK * h.2.2 + k2
        let d := absDiffNat a0 C * absDiffNat a0 C + absDiffNat a1 C * absDiffNat a1 C + absDiffNat a2 C * absDiffNat a2 C
        let e := absDiffNat b0 C * absDiffNat b0 C + absDiffNat b1 C * absDiffNat b1 C + absDiffNat b2 C * absDiffNat b2 C
        let numTr := d * e + dotSqShifted a0 a1 a2 b0 b1 b2 C
        let den := d * e * 48 * 1000000000000
        let (l1, r1) := bTab d
        let (l2, r2) := bTab e
        let c0 := ceilDiv (stab * numTr * (l1 * l2) * 1000000) den
        let c1 := ceilDiv (stab * numTr * (l1 * r2 + r1 * l2) * 1000000) den
        let c2 := ceilDiv (stab * numTr * (r1 * r2) * 1000000) den
        (acc.1 + c0, acc.2.1 + c1, acc.2.2 + c2)) acc) (0, 0, 0)
  acc.1 ≤ e0 && acc.2.1 ≤ e1 && acc.2.2 ≤ e2

theorem lower_all_in_reps :
    (modesKeepLNat.all fun g => modesKeepLNat.all fun h =>
      g == h || orbitRepsL.contains (sortAbsDiffNat g h)) = true := rfl

theorem upper_all_in_reps :
    (modesKeepUNat.all fun g => modesKeepUNat.all fun h =>
      g == h || orbitRepsU.contains (sortAbsDiffNat g h)) = true := rfl

theorem upper_orbits_ok :
    (orbitRepsU.all (checkOneOrbit modesKeepUNat 5 2 2 2 20 bU 166000 385000 228000)) = true := rfl

-- Split lower 36 orbits into 4 chunks of 9 so each stays well below 200k heartbeats!
theorem lower_orbits_ok_0 :
    ((orbitRepsL.take 9).all (checkOneOrbit modesKeepLNat 13 4 4 3 52 bL 215000 371000 162000)) = true := rfl
theorem lower_orbits_ok_1 :
    (((orbitRepsL.drop 9).take 9).all (checkOneOrbit modesKeepLNat 13 4 4 3 52 bL 215000 371000 162000)) = true := rfl
theorem lower_orbits_ok_2 :
    (((orbitRepsL.drop 18).take 9).all (checkOneOrbit modesKeepLNat 13 4 4 3 52 bL 215000 371000 162000)) = true := rfl
theorem lower_orbits_ok_3 :
    ((orbitRepsL.drop 27).all (checkOneOrbit modesKeepLNat 13 4 4 3 52 bL 215000 371000 162000)) = true := rfl

/-! ## Certificate 3: Two single univariate degree-6 Bernstein polynomials -/

lemma bernstein6_pos (y c0 c1 c2 c3 c4 c5 c6 : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3)
    (h4 : 0 < c4) (h5 : 0 < c5) (h6 : 0 < c6) :
    0 < c0 * (1 - y) ^ 6 * y ^ 0 + c1 * (1 - y) ^ 5 * y ^ 1 +
        c2 * (1 - y) ^ 4 * y ^ 2 + c3 * (1 - y) ^ 3 * y ^ 3 +
        c4 * (1 - y) ^ 2 * y ^ 4 + c5 * (1 - y) ^ 1 * y ^ 5 +
        c6 * (1 - y) ^ 0 * y ^ 6 := by
  have h1y : 0 ≤ 1 - y := by linarith
  have ht1 : 0 ≤ c1 * (1 - y) ^ 5 * y ^ 1 := by positivity
  have ht2 : 0 ≤ c2 * (1 - y) ^ 4 * y ^ 2 := by positivity
  have ht3 : 0 ≤ c3 * (1 - y) ^ 3 * y ^ 3 := by positivity
  have ht4 : 0 ≤ c4 * (1 - y) ^ 2 * y ^ 4 := by positivity
  have ht5 : 0 ≤ c5 * (1 - y) ^ 1 * y ^ 5 := by positivity
  by_cases hy : y ≤ 1 / 2
  · have hpos : 0 < c0 * (1 - y) ^ 6 * y ^ 0 := by
      have : (0 : ℝ) < 1 - y := by linarith
      positivity
    have ht6 : 0 ≤ c6 * (1 - y) ^ 0 * y ^ 6 := by positivity
    linarith
  · have hpos : 0 < c6 * (1 - y) ^ 0 * y ^ 6 := by
      have : (0 : ℝ) < y := by linarith
      positivity
    have ht0 : 0 ≤ c0 * (1 - y) ^ 6 * y ^ 0 := by positivity
    linarith

noncomputable def polyLower (f : ℝ) : ℝ :=
  let z := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
  let s := (2537 / 169 : ℝ)
  let K := (29 / 25 : ℝ)
  let g0 := (4 / 25 : ℝ)
  let shell (m cnt b0 b1 : ℝ) : ℝ :=
    let d := m / 169
    let beta := ((1 - f) * b0 + f * b1) / 1000000
    let A := (s - K * z) * (d - z) / (g0 * (s - d)) - z * f
    2 * cnt * (1 - beta * A) ^ 2
  let D0 :=
    shell 1757 2 648341 506385 +
    shell 1809 4 264066 294402 +
    shell 1835 2 209019 199956 +
    shell 1861 4 182153 154588 +
    shell 1913 2 132492 98608 +
    shell 1939 2 113020 80969 +
    shell 1965 4 95134 67131 +
    shell 2043 2 63521 42309 +
    shell 2069 4 54400 36492 +
    shell 2121 2 41851 27729 +
    shell 2147 4 37793 24300 +
    shell 2225 4 25983 16256 +
    shell 2277 2 19603 12174 +
    shell 2329 5 14350 8840 +
    shell 2355 2 12085 7403 +
    shell 2381 2 9950 6079 +
    shell 2433 3 6142 3737 +
    shell 2459 3 4439 2697 +
    shell 2485 4 2863 1733
  let Tenv := (215 / 1000 : ℝ) * (1 - f) ^ 2 + (371 / 1000 : ℝ) * (1 - f) * f + (162 / 1000 : ℝ) * f ^ 2
  6 - D0 - z ^ 2 * f * (1 - f) * Tenv

noncomputable def polyUpper (f : ℝ) : ℝ :=
  let z := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
  let Z := (2003 / 1997 : ℝ) ^ 2 * z
  let s := (162 / 25 : ℝ)
  let K := (29 / 25 : ℝ)
  let g0 := (4 / 25 : ℝ)
  let shell (m cnt b0 b1 : ℝ) : ℝ :=
    let d := m / 25
    let beta := ((1 - f) * b0 + f * b1) / 1000000
    let A := (Z - s) * (K * Z - d) / (g0 * (d - s)) - Z * (1 - f)
    2 * cnt * (1 - beta * A) ^ 2
  let D0 :=
    shell 182 6 8344 15904 +
    shell 192 1 14290 26217 +
    shell 202 6 24112 43956 +
    shell 212 6 38507 67305 +
    shell 222 6 63725 103862 +
    shell 242 9 231097 254873
  let Tenv := (166 / 1000 : ℝ) * (1 - f) ^ 2 + (385 / 1000 : ℝ) * (1 - f) * f + (228 / 1000 : ℝ) * f ^ 2
  6 - D0 - Z ^ 2 * f * (1 - f) * Tenv

theorem polyLower_pos (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : 0 < polyLower f := by
  by_cases h : f ≤ 1 / 2
  · set y := 2 * f
    have hf : f = y / 2 := by ring
    rw [hf]
    have hid : polyLower (y / 2) =
        (2453783684318765121488925253248648721024920677 / 453975417553418610769920000000000000000000000 : ℝ) * (1 - y) ^ 6 * y ^ 0 +
    (448672201445128112398119852937119514528411891 / 17024078158253197903872000000000000000000000 : ℝ) * (1 - y) ^ 5 * y ^ 1 +
    (30890516636280898807349513735210714841932475967 / 680963126330127916154880000000000000000000000 : ℝ) * (1 - y) ^ 4 * y ^ 2 +
    (561520189371931351801060710063449338029661537 / 16213407769764950384640000000000000000000000 : ℝ) * (1 - y) ^ 3 * y ^ 3 +
    (15538497442726070220014517658937777989303804871 / 1361926252660255832309760000000000000000000000 : ℝ) * (1 - y) ^ 2 * y ^ 4 +
    (205343456737499724985677618308624881132277 / 155826802363873665024000000000000000000000 : ℝ) * (1 - y) ^ 1 * y ^ 5 +
    (65327207369547484764899910442574394643 / 594305119618129920000000000000000000000 : ℝ) * (1 - y) ^ 0 * y ^ 6 := by
      unfold polyLower; ring
    rw [hid]
    exact bernstein6_pos y _ _ _ _ _ _ _ (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · set y := 2 * f - 1
    have hf : f = (1 + y) / 2 := by ring
    rw [hf]
    have hid : polyLower ((1 + y) / 2) =
        (65327207369547484764899910442574394643 / 594305119618129920000000000000000000000 : ℝ) * (1 - y) ^ 6 * y ^ 0 +
    (13121333119771498610614279733194426783 / 10118623530121666560000000000000000000000 : ℝ) * (1 - y) ^ 5 * y ^ 1 +
    (2191272926020092020425125645608571956386574437 / 453975417553418610769920000000000000000000000 : ℝ) * (1 - y) ^ 4 * y ^ 2 +
    (5980635993941682142964292771491543071756457 / 277944133195970578022400000000000000000000 : ℝ) * (1 - y) ^ 3 * y ^ 3 +
    (35241607456352800877890716131044902508629191 / 1089541002128204665847808000000000000000000 : ℝ) * (1 - y) ^ 2 * y ^ 4 +
    (3876107446669187362524233858971959519991 / 191147544233018362429440000000000000000 : ℝ) * (1 - y) ^ 1 * y ^ 5 +
    (43420917659227104260008304677126130399 / 9657981182299875154329600000000000000 : ℝ) * (1 - y) ^ 0 * y ^ 6 := by
      unfold polyLower; ring
    rw [hid]
    exact bernstein6_pos y _ _ _ _ _ _ _ (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

theorem polyUpper_pos (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : 0 < polyUpper f := by
  by_cases h : f ≤ 1 / 2
  · set y := 2 * f
    have hf : f = y / 2 := by ring
    rw [hf]
    have hid : polyUpper (y / 2) =
        (1462331547959664958893505531097439626083976503651991 / 298384977737744509634757400854528000000000000000000 : ℝ) * (1 - y) ^ 6 * y ^ 0 +
    (15321719280775613199319455417045015158651986237704193 / 745962444344361274086893502136320000000000000000000 : ℝ) * (1 - y) ^ 5 * y ^ 1 +
    (238638247685334191218172266125563071478871807170194969 / 7459624443443612740868935021363200000000000000000000 : ℝ) * (1 - y) ^ 4 * y ^ 2 +
    (41433592034755136063789804366529923609727950717599387 / 1864906110860903185217233755340800000000000000000000 : ℝ) * (1 - y) ^ 3 * y ^ 3 +
    (45655100489445175542595350135059514760098125076365281 / 7459624443443612740868935021363200000000000000000000 : ℝ) * (1 - y) ^ 2 * y ^ 4 +
    (1173121085307436593147492137850726075746173430134421 / 3729812221721806370434467510681600000000000000000000 : ℝ) * (1 - y) ^ 1 * y ^ 5 +
    (400131943148786890866932039235175312387653396313319 / 7459624443443612740868935021363200000000000000000000 : ℝ) * (1 - y) ^ 0 * y ^ 6 := by
      unfold polyUpper; ring
    rw [hid]
    exact bernstein6_pos y _ _ _ _ _ _ _ (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · set y := 2 * f - 1
    have hf : f = (1 + y) / 2 := by ring
    rw [hf]
    have hid : polyUpper ((1 + y) / 2) =
        (400131943148786890866932039235175312387653396313319 / 7459624443443612740868935021363200000000000000000000 : ℝ) * (1 - y) ^ 6 * y ^ 0 +
    (1227670573585284752054100097560325798579746947745493 / 3729812221721806370434467510681600000000000000000000 : ℝ) * (1 - y) ^ 5 * y ^ 1 +
    (5133399485802628570184603303572834665381540028052889 / 828847160382623637874326113484800000000000000000000 : ℝ) * (1 - y) ^ 4 * y ^ 2 +
    (8483892992787591758625666943196319378210193336995103 / 372981222172180637043446751068160000000000000000000 : ℝ) * (1 - y) ^ 3 * y ^ 3 +
    (15890351571482504807294099963558346364249923716753 / 477415964380391215415611841367244800000000000000 : ℝ) * (1 - y) ^ 2 * y ^ 4 +
    (8672669619357703857252656775323080599691063337243 / 397846636983659346179676534472704000000000000000 : ℝ) * (1 - y) ^ 1 * y ^ 5 +
    (33973121233596585431836681010677252428695221429 / 6365546191738549538874824551563264000000000000 : ℝ) * (1 - y) ^ 0 * y ^ 6 := by
      unfold polyUpper; ring
    rw [hid]
    exact bernstein6_pos y _ _ _ _ _ _ _ (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)


end PC001936Cert

namespace PC001936.Proof

open PC001936 MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Section 1: Unit cell measure, plane wave orthonormality, and finite Bessel -/

lemma normSq_eq_re_mul_conj (z : ℂ) :
    Complex.normSq z = (z * starRingEnd ℂ z).re := by
  simp [Complex.normSq_apply]

lemma unitCell_eq_pi : unitCell = Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
  ext x
  simp [unitCell, Set.mem_Icc, Pi.le_def]

lemma volume_unitCell : volume unitCell = 1 := by
  rw [unitCell_eq_pi]
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
      (Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

lemma volume_unitCell_real : volume.real unitCell = 1 := by
  simp [Measure.real, volume_unitCell]

instance isFiniteMeasure_unitCell : IsFiniteMeasure (volume.restrict unitCell) :=
  ⟨by simp [volume_unitCell]⟩

lemma volume_restrict_unitCell :
    (volume.restrict unitCell : Measure Coordinates) =
      Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [unitCell_eq_pi]
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) = _
  exact Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

lemma planeWave_zero (x : Coordinates) : planeWave 0 x = 1 := by
  simp [planeWave]

lemma planeWave_conj (m : Mode) (x : Coordinates) :
    starRingEnd ℂ (planeWave m x) = planeWave (-m) x := by
  unfold planeWave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, map_sum, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

lemma planeWave_add (m n : Mode) (x : Coordinates) :
    planeWave (m + n) x = planeWave m x * planeWave n x := by
  unfold planeWave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

lemma planeWave_mul_conj (m n : Mode) (x : Coordinates) :
    planeWave m x * starRingEnd ℂ (planeWave n x) = planeWave (m - n) x := by
  rw [planeWave_conj, ← planeWave_add, sub_eq_add_neg]

lemma normSq_planeWave (m : Mode) (x : Coordinates) :
    Complex.normSq (planeWave m x) = 1 := by
  rw [normSq_eq_re_mul_conj, planeWave_mul_conj, sub_self, planeWave_zero]
  simp

lemma norm_planeWave (m : Mode) (x : Coordinates) :
    ‖planeWave m x‖ = 1 := by
  have h := normSq_planeWave m x
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (planeWave m x)]

lemma continuous_planeWave (m : Mode) : Continuous (planeWave m) := by
  unfold planeWave
  fun_prop

lemma integral_one_dim_exp (n : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp [Real.volume_Icc, Measure.real]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hn, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh' : h ≠ 0 := hh
        simp only [Complex.ofReal_add, add_sub_cancel_left, Complex.real_smul]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hh', Complex.ofReal_one]
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) (c * 1) t := h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * (c * 1)) t := h2.cexp
      have h4 := h3.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h4
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hexp : Complex.exp c = 1 := by
      have : c = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c]; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have hgoal : ∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ)) = 0 := by
      rw [heq]
      simp [hexp]
    simpa [c, mul_assoc] using hgoal

lemma integral_planeWave (m : Mode) :
    ∫ x in unitCell, planeWave m x = if m = 0 then 1 else 0 := by
  have hprod : ∀ x : Coordinates, planeWave m x =
      ∏ i : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ) * (x i : ℂ)) := by
    intro x
    unfold planeWave
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring_nf
  simp_rw [hprod]
  rw [volume_restrict_unitCell]
  change (∫ x : Fin 3 → ℝ,
      ∏ i : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ) * (x i : ℂ))
        ∂Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) = _
  rw [integral_fintype_prod_eq_prod
      (f := fun (i : Fin 3) (t : ℝ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ) * (t : ℂ)))]
  simp_rw [integral_one_dim_exp]
  split_ifs with hm
  · subst hm; simp
  · have : ∃ i : Fin 3, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (funext h)
    rcases this with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma integral_planeWave_mul_conj (m n : Mode) :
    ∫ x in unitCell, planeWave m x * starRingEnd ℂ (planeWave n x) =
      if m = n then 1 else 0 := by
  simp_rw [planeWave_mul_conj, integral_planeWave]
  simp [sub_eq_zero]

lemma integrableOn_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Coordinates → E} (hg : Continuous g) :
    IntegrableOn g unitCell :=
  hg.continuousOn.integrableOn_compact isCompact_Icc

lemma integral_normSquared_fourierSum (S : Finset Mode) (c : Mode → Amplitude) :
    ∫ x in unitCell, normSquared (∑ m ∈ S, planeWave m x • c m) =
      ∑ m ∈ S, normSquared (c m) := by
  have hre : ∀ x : Coordinates,
      normSquared (∑ m ∈ S, planeWave m x • c m) =
        (∑ i : Fin 3, ∑ m ∈ S, ∑ n ∈ S,
          (planeWave m x * starRingEnd ℂ (planeWave n x)) *
            (c m i * starRingEnd ℂ (c n i))).re := by
    intro x
    unfold normSquared
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normSq_eq_re_mul_conj]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  simp_rw [hre]
  have hcont_inner : ∀ i : Fin 3, ∀ m ∈ S, ∀ n ∈ S,
      Continuous (fun x => (planeWave m x * starRingEnd ℂ (planeWave n x)) *
        (c m i * starRingEnd ℂ (c n i))) := by
    intro i m _ n _
    have hc1 := continuous_planeWave m
    have hc2 := continuous_planeWave n
    fun_prop
  have hcont_m : ∀ i : Fin 3, ∀ m ∈ S,
      Continuous (fun x => ∑ n ∈ S, (planeWave m x * starRingEnd ℂ (planeWave n x)) *
        (c m i * starRingEnd ℂ (c n i))) :=
    fun i m hm => continuous_finsetSum S fun n hn => hcont_inner i m hm n hn
  have hcont_i : ∀ i : Fin 3,
      Continuous (fun x => ∑ m ∈ S, ∑ n ∈ S,
        (planeWave m x * starRingEnd ℂ (planeWave n x)) *
          (c m i * starRingEnd ℂ (c n i))) :=
    fun i => continuous_finsetSum S fun m hm => hcont_m i m hm
  have hcont_all :
      Continuous (fun x => ∑ i : Fin 3, ∑ m ∈ S, ∑ n ∈ S,
        (planeWave m x * starRingEnd ℂ (planeWave n x)) *
          (c m i * starRingEnd ℂ (c n i))) :=
    continuous_finsetSum Finset.univ fun i _ => hcont_i i
  have hcomp_re :
      (∫ x in unitCell,
        (∑ i : Fin 3, ∑ m ∈ S, ∑ n ∈ S,
          (planeWave m x * starRingEnd ℂ (planeWave n x)) *
            (c m i * starRingEnd ℂ (c n i))).re) =
      (∫ x in unitCell,
        ∑ i : Fin 3, ∑ m ∈ S, ∑ n ∈ S,
          (planeWave m x * starRingEnd ℂ (planeWave n x)) *
            (c m i * starRingEnd ℂ (c n i))).re := by
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrableOn_continuous hcont_all)
  rw [hcomp_re]
  rw [integral_finsetSum _ (fun i _ => integrableOn_continuous (hcont_i i))]
  simp only [Complex.re_sum]
  have hstep : ∀ i : Fin 3,
      (∫ x in unitCell, ∑ m ∈ S, ∑ n ∈ S,
        (planeWave m x * starRingEnd ℂ (planeWave n x)) *
          (c m i * starRingEnd ℂ (c n i))).re =
      ∑ m ∈ S, Complex.normSq (c m i) := by
    intro i
    rw [integral_finsetSum _ (fun m hm => integrableOn_continuous (hcont_m i m hm))]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ (fun n hn => integrableOn_continuous (hcont_inner i m hm n hn))]
    have hmul : ∀ n ∈ S,
        (∫ x in unitCell, (planeWave m x * starRingEnd ℂ (planeWave n x)) *
          (c m i * starRingEnd ℂ (c n i))) =
        (if m = n then 1 else 0) * (c m i * starRingEnd ℂ (c n i)) := by
      intro n _
      rw [integral_mul_const, integral_planeWave_mul_conj]
    rw [Finset.sum_congr rfl hmul]
    simp [hm, normSq_eq_re_mul_conj]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  rfl

/-! ## Finite Bessel's Inequality for bounded measurable `w : Coordinates → ℝ` -/

lemma integrableOn_of_bound_unitCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Coordinates → E} (hm : AEStronglyMeasurable g (volume.restrict unitCell))
    (C : ℝ) (hb : ∀ᵐ x ∂volume.restrict unitCell, ‖g x‖ ≤ C) :
    IntegrableOn g unitCell :=
  MeasureTheory.Integrable.of_bound hm C hb

lemma finite_bessel_unitCell (w : Coordinates → ℝ)
    (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (F : Finset Mode) (h0F : (0 : Mode) ∉ F) :
    let f : ℝ := ∫ x in unitCell, w x
    let what (m : Mode) : ℂ := ∫ x in unitCell, (w x : ℂ) * starRingEnd ℂ (planeWave m x)
    ∑ m ∈ F, Complex.normSq (what m) ≤ f * (1 - f) := by
  intro f what
  set S : Finset Mode := insert 0 F
  have hw_int : IntegrableOn w unitCell :=
    integrableOn_of_bound_unitCell hwm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  have hw2_int : IntegrableOn (fun x => w x ^ 2) unitCell :=
    integrableOn_of_bound_unitCell (hwm.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hw0 x, hw1 x])
  have hw_pw_int : ∀ m : Mode,
      IntegrableOn (fun x => (w x : ℂ) * starRingEnd ℂ (planeWave m x)) unitCell := by
    intro m
    have hsm : AEStronglyMeasurable (fun x => (w x : ℂ) * starRingEnd ℂ (planeWave m x))
        (volume.restrict unitCell) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hwm.aestronglyMeasurable).mul ?_
      exact (Complex.continuous_conj.comp (continuous_planeWave m)).aestronglyMeasurable
    refine integrableOn_of_bound_unitCell hsm 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x), Complex.norm_conj, norm_planeWave,
      mul_one]
    exact hw1 x
  have hw_pw_int' : ∀ m : Mode,
      IntegrableOn (fun x => (w x : ℂ) * planeWave m x) unitCell := by
    intro m
    have := hw_pw_int (-m)
    simpa [planeWave_conj] using this
  have hwhat_conj : ∀ m : Mode,
      ∫ x in unitCell, (w x : ℂ) * planeWave m x = starRingEnd ℂ (what m) := by
    intro m
    have : starRingEnd ℂ (what m) =
        ∫ x in unitCell, starRingEnd ℂ ((w x : ℂ) * starRingEnd ℂ (planeWave m x)) := by
      simpa [what] using (integral_conj (μ := volume.restrict unitCell)
        (f := fun x => (w x : ℂ) * starRingEnd ℂ (planeWave m x))).symm
    rw [this]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp [Complex.conj_ofReal]
  have hwhat0 : what 0 = (f : ℂ) := by
    simp only [what, planeWave_zero, map_one, mul_one]
    exact integral_ofReal
  set G : Coordinates → ℂ := fun x => (w x : ℂ) - ∑ m ∈ S, what m * planeWave m x
  have hG_nonneg : 0 ≤ ∫ x in unitCell, Complex.normSq (G x) :=
    integral_nonneg fun x => Complex.normSq_nonneg _
  have hG_expand : ∀ x : Coordinates,
      Complex.normSq (G x) =
        (w x ^ 2 - 2 * ∑ m ∈ S, (what m * ((w x : ℂ) * planeWave m x)).re) +
        (∑ m ∈ S, ∑ n ∈ S,
          (what m * starRingEnd ℂ (what n)) *
            (planeWave m x * starRingEnd ℂ (planeWave n x))).re := by
    intro x
    rw [normSq_eq_re_mul_conj]
    simp only [G, map_sub, map_sum, map_mul, Complex.conj_ofReal]
    have hmul :
        ((w x : ℂ) - ∑ m ∈ S, what m * planeWave m x) *
          ((w x : ℂ) - ∑ n ∈ S, starRingEnd ℂ (what n) * starRingEnd ℂ (planeWave n x)) =
        ((w x ^ 2 : ℝ) : ℂ) -
          (∑ m ∈ S, what m * ((w x : ℂ) * planeWave m x)) -
          (∑ n ∈ S, starRingEnd ℂ (what n) * ((w x : ℂ) * starRingEnd ℂ (planeWave n x))) +
          ∑ m ∈ S, ∑ n ∈ S,
            (what m * starRingEnd ℂ (what n)) *
              (planeWave m x * starRingEnd ℂ (planeWave n x)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [Finset.sum_mul, Finset.mul_sum]
      push_cast
      have h1 : ∑ m ∈ S, what m * planeWave m x * (w x : ℂ) =
          ∑ m ∈ S, what m * ((w x : ℂ) * planeWave m x) := by
        refine Finset.sum_congr rfl fun m _ => by ring
      have h2 : ∑ n ∈ S, (w x : ℂ) * (starRingEnd ℂ (what n) * starRingEnd ℂ (planeWave n x)) =
          ∑ n ∈ S, starRingEnd ℂ (what n) * ((w x : ℂ) * starRingEnd ℂ (planeWave n x)) := by
        refine Finset.sum_congr rfl fun n _ => by ring
      have h3 : ∑ n ∈ S, ∑ m ∈ S,
          what m * planeWave m x * (starRingEnd ℂ (what n) * starRingEnd ℂ (planeWave n x)) =
          ∑ m ∈ S, ∑ n ∈ S,
            (what m * starRingEnd ℂ (what n)) *
              (planeWave m x * starRingEnd ℂ (planeWave n x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
      rw [h1, h2, h3]
      ring
    rw [hmul]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
    have hconj_re : ∀ n ∈ S,
        (starRingEnd ℂ (what n) * ((w x : ℂ) * starRingEnd ℂ (planeWave n x))).re =
        (what n * ((w x : ℂ) * planeWave n x)).re := by
      intro n _
      have := Complex.conj_re (what n * ((w x : ℂ) * planeWave n x))
      simp
    rw [Finset.sum_congr rfl hconj_re]
    ring
  have hint_term2 : IntegrableOn
      (fun x => 2 * ∑ m ∈ S, (what m * ((w x : ℂ) * planeWave m x)).re) unitCell := by
    refine Integrable.const_mul ?_ 2
    refine integrable_finsetSum _ fun m _ => ?_
    exact Complex.reCLM.integrable_comp ((hw_pw_int' m).const_mul (what m))
  have hcont_t3_inner : ∀ m ∈ S, ∀ n ∈ S,
      Continuous (fun x => (what m * starRingEnd ℂ (what n)) *
        (planeWave m x * starRingEnd ℂ (planeWave n x))) := by
    intro m _ n _
    have hc1 := continuous_planeWave m
    have hc2 := continuous_planeWave n
    fun_prop
  have hcont_t3_m : ∀ m ∈ S,
      Continuous (fun x => ∑ n ∈ S, (what m * starRingEnd ℂ (what n)) *
        (planeWave m x * starRingEnd ℂ (planeWave n x))) :=
    fun m hm => continuous_finsetSum S fun n hn => hcont_t3_inner m hm n hn
  have hcont_t3_all :
      Continuous (fun x => ∑ m ∈ S, ∑ n ∈ S, (what m * starRingEnd ℂ (what n)) *
        (planeWave m x * starRingEnd ℂ (planeWave n x))) :=
    continuous_finsetSum S fun m hm => hcont_t3_m m hm
  have hint_term3 : IntegrableOn
      (fun x => (∑ m ∈ S, ∑ n ∈ S,
        (what m * starRingEnd ℂ (what n)) *
          (planeWave m x * starRingEnd ℂ (planeWave n x))).re) unitCell :=
    integrableOn_continuous (Complex.continuous_re.comp hcont_t3_all)
  have hG_int_eq :
      ∫ x in unitCell, Complex.normSq (G x) =
        (∫ x in unitCell, w x ^ 2) - ∑ m ∈ S, Complex.normSq (what m) := by
    simp_rw [hG_expand]
    have hsub12 : IntegrableOn (fun y => w y ^ 2 - 2 * ∑ m ∈ S, (what m * ((w y : ℂ) * planeWave m y)).re) unitCell :=
      hw2_int.sub hint_term2
    rw [integral_add hsub12 hint_term3, integral_sub hw2_int hint_term2]
    have hI2 : ∫ x in unitCell, 2 * ∑ m ∈ S, (what m * ((w x : ℂ) * planeWave m x)).re =
        2 * ∑ m ∈ S, Complex.normSq (what m) := by
      rw [integral_const_mul]
      congr 1
      have hre_int : ∀ m ∈ S,
          IntegrableOn (fun x => (what m * ((w x : ℂ) * planeWave m x)).re) unitCell :=
        fun m _ => Complex.reCLM.integrable_comp ((hw_pw_int' m).const_mul (what m))
      rw [integral_finsetSum S hre_int]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcomm : (∫ x in unitCell, (what m * ((w x : ℂ) * planeWave m x)).re) =
          (∫ x in unitCell, what m * ((w x : ℂ) * planeWave m x)).re :=
        ContinuousLinearMap.integral_comp_comm Complex.reCLM ((hw_pw_int' m).const_mul (what m))
      rw [hcomm, integral_const_mul, hwhat_conj, normSq_eq_re_mul_conj]
    have hI3 : ∫ x in unitCell,
        (∑ m ∈ S, ∑ n ∈ S,
          (what m * starRingEnd ℂ (what n)) *
            (planeWave m x * starRingEnd ℂ (planeWave n x))).re =
        ∑ m ∈ S, Complex.normSq (what m) := by
      have hcomm : (∫ x in unitCell,
          (∑ m ∈ S, ∑ n ∈ S,
            (what m * starRingEnd ℂ (what n)) *
              (planeWave m x * starRingEnd ℂ (planeWave n x))).re) =
          (∫ x in unitCell,
            ∑ m ∈ S, ∑ n ∈ S,
              (what m * starRingEnd ℂ (what n)) *
                (planeWave m x * starRingEnd ℂ (planeWave n x))).re :=
        ContinuousLinearMap.integral_comp_comm Complex.reCLM (integrableOn_continuous hcont_t3_all)
      rw [hcomm, integral_finsetSum _ (fun m hm => integrableOn_continuous (hcont_t3_m m hm))]
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [integral_finsetSum _ (fun n hn => integrableOn_continuous (hcont_t3_inner m hm n hn))]
      have hmul : ∀ n ∈ S,
          (∫ x in unitCell, (what m * starRingEnd ℂ (what n)) *
            (planeWave m x * starRingEnd ℂ (planeWave n x))) =
          (what m * starRingEnd ℂ (what n)) * (if m = n then 1 else 0) := by
        intro n _
        rw [integral_const_mul, integral_planeWave_mul_conj]
      rw [Finset.sum_congr rfl hmul]
      simp [hm, normSq_eq_re_mul_conj]
    rw [hI2, hI3]
    ring
  have hw2_le_w : ∫ x in unitCell, w x ^ 2 ≤ f := by
    refine setIntegral_mono_on hw2_int hw_int measurableSet_Icc fun x _ => ?_
    nlinarith [hw0 x, hw1 x]
  have hS_split : ∑ m ∈ S, Complex.normSq (what m) = f ^ 2 + ∑ m ∈ F, Complex.normSq (what m) := by
    rw [Finset.sum_insert h0F, hwhat0, Complex.normSq_ofReal, sq]
  linarith [hG_nonneg, hG_int_eq, hw2_le_w, hS_split]

/-! ## Wavevector, Lagrange identity, and Rayleigh quotient basics -/

def wavevecReal (k : Coordinates) (m : Mode) : Fin 3 → ℝ :=
  let q : Coordinates := fun i => k i + (m i : ℝ)
  ![q 1 + q 2, q 0 + q 2, q 0 + q 1]

def waveSq (k : Coordinates) (m : Mode) : ℝ :=
  ∑ i : Fin 3, (wavevecReal k m i) ^ 2

lemma waveSq_nonneg (k : Coordinates) (m : Mode) : 0 ≤ waveSq k m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma wavevector_eq_ofReal (k : Coordinates) (m : Mode) (i : Fin 3) :
    wavevector k m i = (wavevecReal k m i : ℂ) := by
  fin_cases i <;> simp [wavevector, wavevecReal]

lemma normSquared_crossProduct_add_dot (v : Fin 3 → ℝ) (a : Amplitude) :
    normSquared (crossProduct (fun i => (v i : ℂ)) a) +
      Complex.normSq (∑ i : Fin 3, (v i : ℂ) * a i) =
    (∑ i : Fin 3, (v i) ^ 2) * normSquared a := by
  simp only [normSquared, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma mem_transverse_iff (k : Coordinates) (h : FourierField) :
    h ∈ transverse k ↔ ∀ m : Mode, ∑ i : Fin 3, wavevector k m i * h m i = 0 := by
  simp [transverse, modeDivergence, LinearMap.mem_ker, Finset.sum_apply]

lemma normSquared_crossProduct_of_transverse (k : Coordinates) (h : FourierField)
    (hh : h ∈ transverse k) (m : Mode) :
    normSquared (crossProduct (wavevector k m) (h m)) =
      waveSq k m * normSquared (h m) := by
  have hdiv : ∑ i : Fin 3, (wavevecReal k m i : ℂ) * h m i = 0 := by
    have := (mem_transverse_iff k h).mp hh m
    simpa [wavevector_eq_ofReal] using this
  have hlag := normSquared_crossProduct_add_dot (wavevecReal k m) (h m)
  rw [hdiv, map_zero, add_zero] at hlag
  have hvec : (fun i => (wavevecReal k m i : ℂ)) = wavevector k m :=
    funext fun i => (wavevector_eq_ofReal k m i).symm
  rw [hvec] at hlag
  exact hlag

lemma integral_normSquared_blochCurl (k : Coordinates) (h : FourierField)
    (hh : h ∈ transverse k) :
    ∫ x in unitCell, normSquared (blochCurl k h x) =
      h.sum fun m a => waveSq k m * normSquared a := by
  have hcurl : ∀ x, blochCurl k h x =
      ∑ m ∈ h.support, planeWave m x • crossProduct (wavevector k m) (h m) := fun _ => rfl
  simp_rw [hcurl]
  rw [integral_normSquared_fourierSum h.support (fun m => crossProduct (wavevector k m) (h m))]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun m _ => normSquared_crossProduct_of_transverse k h hh m

lemma normSquared_nonneg (a : Amplitude) : 0 ≤ normSquared a :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma normSquared_eq_zero_iff (a : Amplitude) : normSquared a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext i
    have hi : Complex.normSq (a i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (a j))).mp h i
        (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · intro h; subst h; simp [normSquared]

lemma fourierField_normSq_pos {h : FourierField} (hh : h ≠ 0) :
    0 < h.sum (fun _ a => normSquared a) := by
  have hne : h.support.Nonempty := Finsupp.support_nonempty_iff.mpr hh
  rcases hne with ⟨m, hm⟩
  have hm_ne : h m ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hm_pos : 0 < normSquared (h m) :=
    lt_of_le_of_ne (normSquared_nonneg _) (Ne.symm (mt (normSquared_eq_zero_iff _).mp hm_ne))
  exact Finset.sum_pos' (fun n _ => normSquared_nonneg (h n)) ⟨m, hm, hm_pos⟩

lemma continuous_blochCurl (k : Coordinates) (h : FourierField) :
    Continuous (blochCurl k h) := by
  unfold blochCurl Finsupp.sum
  refine continuous_finsetSum _ fun m _ => ?_
  exact (continuous_planeWave m).smul continuous_const

lemma continuous_normSquared_blochCurl (k : Coordinates) (h : FourierField) :
    Continuous (fun x => normSquared (blochCurl k h x)) := by
  unfold normSquared
  refine continuous_finsetSum _ fun i _ => ?_
  exact Complex.continuous_normSq.comp ((continuous_apply i).comp (continuous_blochCurl k h))

lemma integrableOn_inv_eps_mul_curl {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates) (h : FourierField) :
    IntegrableOn (fun x => (ε x)⁻¹ * normSquared (blochCurl k h x)) unitCell := by
  have hcont := continuous_normSquared_blochCurl k h
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact unitCell).exists_bound_of_continuousOn hcont.continuousOn
  have hsm : AEStronglyMeasurable (fun x => (ε x)⁻¹ * normSquared (blochCurl k h x))
      (volume.restrict unitCell) :=
    (hε.2.1.inv).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  refine integrableOn_of_bound_unitCell hsm (max M 0) ?_
  filter_upwards [hε.2.2, ae_restrict_mem measurableSet_Icc] with x hx hxU
  have hinv_nn : 0 ≤ (ε x)⁻¹ := inv_nonneg.mpr (by linarith [hx.1])
  have hinv_le : (ε x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.1
  have hnc := hM x hxU
  rw [Real.norm_of_nonneg (mul_nonneg hinv_nn (normSquared_nonneg _))]
  rw [Real.norm_of_nonneg (normSquared_nonneg _)] at hnc
  calc (ε x)⁻¹ * normSquared (blochCurl k h x)
      ≤ 1 * normSquared (blochCurl k h x) := mul_le_mul_of_nonneg_right hinv_le (normSquared_nonneg _)
    _ = normSquared (blochCurl k h x) := one_mul _
    _ ≤ M := hnc
    _ ≤ max M 0 := le_max_left _ _

lemma rayleigh_nonneg {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates) (h : FourierField) :
    0 ≤ rayleigh ε k h := by
  unfold rayleigh
  refine div_nonneg ?_ (Finset.sum_nonneg fun _ _ => normSquared_nonneg _)
  refine integral_nonneg_of_ae ?_
  filter_upwards [hε.2.2] with x hx
  exact mul_nonneg (inv_nonneg.mpr (by linarith [hx.1])) (normSquared_nonneg _)

lemma rayleigh_le_free {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates) (h : FourierField) :
    rayleigh ε k h ≤ rayleigh (fun _ => 1) k h := by
  unfold rayleigh
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSquared_nonneg _)
  have hint1 := integrableOn_inv_eps_mul_curl hε k h
  have hint2 : IntegrableOn (fun x => (1 : ℝ)⁻¹ * normSquared (blochCurl k h x)) unitCell := by
    simpa using integrableOn_continuous (continuous_normSquared_blochCurl k h)
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [hε.2.2] with x hx
  simp only [inv_one, one_mul]
  exact mul_le_of_le_one_left (normSquared_nonneg _) (inv_le_one_of_one_le₀ hx.1)

lemma rayleigh_free_eq (k : Coordinates) (h : FourierField) (hh : h ∈ transverse k) :
    rayleigh (fun _ => 1) k h =
      (h.sum fun m a => waveSq k m * normSquared a) /
        h.sum (fun _ a => normSquared a) := by
  unfold rayleigh
  simp only [inv_one, one_mul]
  rw [integral_normSquared_blochCurl k h hh]

lemma rayleigh_bddAbove_of_finite {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates)
    (S : Submodule ℂ FourierField) (hS : S ≤ transverse k) [Module.Finite ℂ S] :
    BddAbove (rayleigh ε k '' {h | h ∈ S ∧ h ≠ 0}) := by
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let b := Module.finBasis ℂ S
  let F : Finset Mode := Finset.univ.biUnion fun i => (b i : FourierField).support
  let B : ℝ := ∑ m ∈ F, waveSq k m
  refine ⟨B, ?_⟩
  rintro _ ⟨h, ⟨hhS, hhne⟩, rfl⟩
  have hsupp : h.support ⊆ F := by
    have hrep := b.sum_repr ⟨h, hhS⟩
    have hval : h = ∑ i, b.repr ⟨h, hhS⟩ i • (b i : FourierField) := by
      have := congrArg Subtype.val hrep
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
    intro m hm
    rw [Finsupp.mem_support_iff] at hm
    rw [hval, Finsupp.finsetSum_apply] at hm
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finsupp.smul_apply] at hi
    have hbm : (b i : FourierField) m ≠ 0 := by
      intro hz; apply hi; simp [hz]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hbm⟩
  calc rayleigh ε k h
      ≤ rayleigh (fun _ => 1) k h := rayleigh_le_free hε k h
    _ = (h.sum fun m a => waveSq k m * normSquared a) /
          h.sum (fun _ a => normSquared a) := rayleigh_free_eq k h (hS hhS)
    _ ≤ (h.sum fun _ a => B * normSquared a) /
          h.sum (fun _ a => normSquared a) := by
        refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSquared_nonneg _)
        refine Finset.sum_le_sum fun m hm => ?_
        refine mul_le_mul_of_nonneg_right ?_ (normSquared_nonneg _)
        exact Finset.single_le_sum (fun n _ => waveSq_nonneg k n) (hsupp hm)
    _ = B := by
        have hpos := fourierField_normSq_pos hhne
        have hmul : (h.sum fun _ a => B * normSquared a) = B * h.sum (fun _ a => normSquared a) := by
          unfold Finsupp.sum
          rw [Finset.mul_sum]
        rw [hmul, mul_div_cancel_right₀ _ (ne_of_gt hpos)]

end

end PC001936.Proof

namespace PC001936.EmptyLattice

open PC001936 PC001936.Proof PC001936Cert MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## 1. Primitive ↔ Cartesian lattice coordinates and B₃ symmetry -/

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

def T_mat (q : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  match i with
  | ⟨0, _⟩ => q 1 + q 2
  | ⟨1, _⟩ => q 0 + q 2
  | ⟨2, _⟩ => q 0 + q 1

def T_inv (p : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  match i with
  | ⟨0, _⟩ => (-p 0 + p 1 + p 2) / 2
  | ⟨1, _⟩ => (p 0 - p 1 + p 2) / 2
  | ⟨2, _⟩ => (p 0 + p 1 - p 2) / 2

lemma T_mat_inv (p : Fin 3 → ℝ) : T_mat (T_inv p) = p := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_mat, T_inv] <;> ring

lemma T_inv_mat (q : Fin 3 → ℝ) : T_inv (T_mat q) = q := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_mat, T_inv] <;> ring

def isEven (g : Mode) : Prop := (g 0 + g 1 + g 2) % 2 = 0

def T_int (m : Mode) : Mode := fun i =>
  match i with
  | ⟨0, _⟩ => m 1 + m 2
  | ⟨1, _⟩ => m 0 + m 2
  | ⟨2, _⟩ => m 0 + m 1

def T_int_inv (g : Mode) : Mode := fun i =>
  match i with
  | ⟨0, _⟩ => (-g 0 + g 1 + g 2) / 2
  | ⟨1, _⟩ => (g 0 - g 1 + g 2) / 2
  | ⟨2, _⟩ => (g 0 + g 1 - g 2) / 2

lemma T_int_isEven (m : Mode) : isEven (T_int m) := by
  change ((m 1 + m 2) + (m 0 + m 2) + (m 0 + m 1)) % 2 = 0
  omega

lemma T_int_left_inv (m : Mode) : T_int_inv (T_int m) = m := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_int, T_int_inv] <;> omega

lemma T_int_right_inv {g : Mode} (hg : isEven g) : T_int (T_int_inv g) = g := by
  simp only [isEven] at hg
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_int, T_int_inv] <;> omega

lemma wavevecReal_eq (k : Coordinates) (m : Mode) (i : Fin 3) :
    wavevecReal k m i = T_mat k i + (T_int m i : ℝ) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [wavevecReal, T_mat, T_int, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_add] <;>
    ring

lemma wavevecReal_eq_zero_iff {k : Coordinates} (hk : k ∈ reciprocalCell) (m : Mode) :
    wavevecReal k m = 0 ↔ k = 0 ∧ m = 0 := by
  constructor
  · intro h
    have hT : T_mat (fun i => k i + (m i : ℝ)) = 0 := by
      ext i
      have hi := congrFun h i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simpa only [wavevecReal, T_mat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hi
    have hq : ∀ i : Fin 3, k i + (m i : ℝ) = 0 := by
      have hinv := congrArg T_inv hT
      rw [T_inv_mat] at hinv
      intro i
      have := congrFun hinv i
      rcases fin3_cases i with rfl | rfl | rfl <;> simpa [T_inv] using this
    have hk_eq : ∀ i : Fin 3, k i = -(m i : ℝ) := fun i => by linarith [hq i]
    have hm0 : ∀ i : Fin 3, m i = 0 := by
      intro i
      have hlo : -(1 / 2 : ℝ) ≤ k i := hk.1 i
      have hhi : k i ≤ 1 / 2 := hk.2 i
      rw [hk_eq i] at hlo hhi
      have h1 : (-1 : ℤ) < m i := by
        by_contra hle; push Not at hle
        have : (m i : ℝ) ≤ -1 := by exact_mod_cast hle
        linarith
      have h2 : m i < (1 : ℤ) := by
        by_contra hge; push Not at hge
        have : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hge
        linarith
      omega
    refine ⟨funext fun i => ?_, funext hm0⟩
    rw [hk_eq i, hm0 i]; simp
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i <;> simp [wavevecReal]

/-! ## 2. Cubic signed-permutation group B₃ -/

abbrev B3 := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

def B3_mul (σ τ : B3) : B3 :=
  (τ.1 * σ.1, fun i => Bool.xor (σ.2 i) (τ.2 (σ.1 i)))

def B3_inv (σ : B3) : B3 :=
  (σ.1⁻¹, fun i => σ.2 (σ.1⁻¹ i))

def actR (σ : B3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (if σ.2 i = true then (-1 : ℝ) else 1) * v (σ.1 i)

def actZ (σ : B3) (g : Mode) : Mode :=
  fun i => (if σ.2 i = true then (-1 : ℤ) else 1) * g (σ.1 i)

lemma actR_mul (σ τ : B3) (v : Fin 3 → ℝ) :
    actR (B3_mul σ τ) v = actR σ (actR τ v) := by
  ext i
  simp only [actR, B3_mul, Equiv.Perm.mul_apply]
  by_cases h1 : σ.2 i = true <;> by_cases h2 : τ.2 (σ.1 i) = true <;> simp [h1, h2]

lemma actZ_mul (σ τ : B3) (g : Mode) :
    actZ (B3_mul σ τ) g = actZ σ (actZ τ g) := by
  ext i
  simp only [actZ, B3_mul, Equiv.Perm.mul_apply]
  by_cases h1 : σ.2 i = true <;> by_cases h2 : τ.2 (σ.1 i) = true <;> simp [h1, h2]

lemma actR_inv_left (σ : B3) (v : Fin 3 → ℝ) : actR (B3_inv σ) (actR σ v) = v := by
  ext i
  simp only [actR, B3_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  by_cases h : σ.2 (σ.1.symm i) = true <;> simp [h]

lemma actR_inv_right (σ : B3) (v : Fin 3 → ℝ) : actR σ (actR (B3_inv σ) v) = v := by
  ext i
  simp only [actR, B3_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  by_cases h : σ.2 i = true <;> simp [h]

lemma actZ_inv_left (σ : B3) (g : Mode) : actZ (B3_inv σ) (actZ σ g) = g := by
  ext i
  simp only [actZ, B3_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  by_cases h : σ.2 (σ.1.symm i) = true <;> simp [h]

lemma actZ_inv_right (σ : B3) (g : Mode) : actZ σ (actZ (B3_inv σ) g) = g := by
  ext i
  simp only [actZ, B3_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  by_cases h : σ.2 i = true <;> simp [h]

lemma actR_dot (σ : B3) (u v : Fin 3 → ℝ) :
    ∑ i : Fin 3, actR σ u i * actR σ v i = ∑ i : Fin 3, u i * v i := by
  have hterm : ∀ i : Fin 3, actR σ u i * actR σ v i = u (σ.1 i) * v (σ.1 i) := by
    intro i; simp only [actR]; by_cases h : σ.2 i = true <;> simp [h]
  simp_rw [hterm]
  exact Equiv.sum_comp σ.1 (fun i => u i * v i)

lemma actR_sq (σ : B3) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (actR σ v i) ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  simpa only [sq] using actR_dot σ v v

lemma actR_add_actZ (σ : B3) (p : Fin 3 → ℝ) (g : Mode) (i : Fin 3) :
    actR σ (fun j => p j + (g j : ℝ)) i = actR σ p i + (actZ σ g i : ℝ) := by
  simp only [actR, actZ]
  by_cases h : σ.2 i = true <;> simp [h, mul_add]

lemma actZ_isEven (σ : B3) {g : Mode} (hg : isEven g) : isEven (actZ σ g) := by
  have hmod : ∀ i : Fin 3, actZ σ g i % 2 = g (σ.1 i) % 2 := by
    intro i; simp only [actZ]; by_cases h : σ.2 i = true <;> simp [h]
  have hsum_eq : ∑ i : Fin 3, g (σ.1 i) = ∑ i : Fin 3, g i := Equiv.sum_comp σ.1 g
  simp only [Fin.sum_univ_three] at hsum_eq
  simp only [isEven] at hg ⊢
  have h0 := hmod 0; have h1 := hmod 1; have h2 := hmod 2
  omega

lemma actZ_sub (σ : B3) (g h : Mode) :
    actZ σ (g - h) = actZ σ g - actZ σ h := by
  ext i; simp only [actZ, Pi.sub_apply]
  by_cases hs : σ.2 i = true
  · simp [hs]; ring
  · simp [hs]

lemma actZ_add (σ : B3) (g h : Mode) :
    actZ σ (g + h) = actZ σ g + actZ σ h := by
  ext i; simp only [actZ, Pi.add_apply]
  by_cases hs : σ.2 i = true
  · simp [hs]; ring
  · simp [hs]

/-! ## 3. Orbit sorting and stabilizer counting in B₃ -/

def sortAbsZ (g : Mode) : ℕ × ℕ × ℕ :=
  sort3 (g 0).natAbs (g 1).natAbs (g 2).natAbs

def ofSortedNat (q : ℕ × ℕ × ℕ) : Mode := fun i =>
  match i with
  | ⟨0, _⟩ => (q.1 : ℤ)
  | ⟨1, _⟩ => (q.2.1 : ℤ)
  | ⟨2, _⟩ => (q.2.2 : ℤ)

lemma sort3_eq (a b c : ℕ) :
    sort3 a b c =
      if a ≤ b then
        if b ≤ c then (a, b, c)
        else if a ≤ c then (a, c, b)
        else (c, a, b)
      else
        if a ≤ c then (b, a, c)
        else if b ≤ c then (b, c, a)
        else (c, b, a) := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> split_ifs <;> omega

lemma sort3_le (a b c : ℕ) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  rw [sort3_eq]
  split_ifs <;> dsimp only <;> exact ⟨by omega, by omega⟩

lemma sort3_perm_eq (a b c : ℕ) :
    sort3 a c b = sort3 a b c ∧ sort3 b a c = sort3 a b c := by
  constructor
  · rw [sort3_eq a c b, sort3_eq a b c]
    split_ifs <;> ext <;> dsimp <;> omega
  · rw [sort3_eq b a c, sort3_eq a b c]
    split_ifs <;> ext <;> dsimp <;> omega

lemma exists_perm_sort3 (f : Fin 3 → ℕ) :
    ∃ π : Equiv.Perm (Fin 3),
      (f (π 0), f (π 1), f (π 2)) = sort3 (f 0) (f 1) (f 2) := by
  rw [sort3_eq]
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨1, by simp [h01, h12]⟩
    · by_cases h02 : f 0 ≤ f 2
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have h0 : π 0 = 0 := by decide
        have h1 : π 1 = 2 := by decide
        have h2 : π 2 = 1 := by decide
        exact ⟨π, by simp [h01, h12, h02, h0, h1, h2]⟩
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
        have h0 : π 0 = 2 := by decide
        have h1 : π 1 = 0 := by decide
        have h2 : π 2 = 1 := by decide
        exact ⟨π, by simp [h01, h12, h02, h0, h1, h2]⟩
  · by_cases h02 : f 0 ≤ f 2
    · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have h0 : π 0 = 1 := by decide
      have h1 : π 1 = 0 := by decide
      have h2 : π 2 = 2 := by decide
      exact ⟨π, by simp [h01, h02, h0, h1, h2]⟩
    · by_cases h12 : f 1 ≤ f 2
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        have h0 : π 0 = 1 := by decide
        have h1 : π 1 = 2 := by decide
        have h2 : π 2 = 0 := by decide
        exact ⟨π, by simp [h01, h02, h12, h0, h1, h2]⟩
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have h0 : π 0 = 2 := by decide
        have h1 : π 1 = 1 := by decide
        have h2 : π 2 = 0 := by decide
        exact ⟨π, by simp [h01, h02, h12, h0, h1, h2]⟩

lemma exists_actZ_to_sorted (g : Mode) :
    ∃ σ : B3, actZ σ g = ofSortedNat (sortAbsZ g) := by
  obtain ⟨π, hπ⟩ := exists_perm_sort3 (fun i => (g i).natAbs)
  let s : Fin 3 → Bool := fun i => decide (g (π i) < 0)
  refine ⟨(π, s), ?_⟩
  have h0 : (g (π 0)).natAbs = (sortAbsZ g).1 := congrArg Prod.fst hπ
  have h1 : (g (π 1)).natAbs = (sortAbsZ g).2.1 := congrArg (fun p => p.2.1) hπ
  have h2 : (g (π 2)).natAbs = (sortAbsZ g).2.2 := congrArg (fun p => p.2.2) hπ
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · change (if decide (g (π 0) < 0) = true then (-1 : ℤ) else 1) * g (π 0) = ((sortAbsZ g).1 : ℤ)
    rw [← h0, Int.natCast_natAbs]
    by_cases hlt : g (π 0) < 0
    · simp [hlt, abs_of_neg hlt]
    · simp [hlt, abs_of_nonneg (le_of_not_gt hlt)]
  · change (if decide (g (π 1) < 0) = true then (-1 : ℤ) else 1) * g (π 1) = ((sortAbsZ g).2.1 : ℤ)
    rw [← h1, Int.natCast_natAbs]
    by_cases hlt : g (π 1) < 0
    · simp [hlt, abs_of_neg hlt]
    · simp [hlt, abs_of_nonneg (le_of_not_gt hlt)]
  · change (if decide (g (π 2) < 0) = true then (-1 : ℤ) else 1) * g (π 2) = ((sortAbsZ g).2.2 : ℤ)
    rw [← h2, Int.natCast_natAbs]
    by_cases hlt : g (π 2) < 0
    · simp [hlt, abs_of_neg hlt]
    · simp [hlt, abs_of_nonneg (le_of_not_gt hlt)]

lemma sortAbsZ_actZ (σ : B3) (g : Mode) : sortAbsZ (actZ σ g) = sortAbsZ g := by
  have habs : ∀ i : Fin 3, (actZ σ g i).natAbs = (g (σ.1 i)).natAbs := by
    intro i; simp only [actZ]; by_cases h : σ.2 i = true <;> simp [h]
  unfold sortAbsZ
  simp only [habs]
  set f : Fin 3 → ℕ := fun i => (g i).natAbs
  have h01 : σ.1 0 ≠ σ.1 1 := σ.1.injective.ne (by decide)
  have h02 : σ.1 0 ≠ σ.1 2 := σ.1.injective.ne (by decide)
  have h12 : σ.1 1 ≠ σ.1 2 := σ.1.injective.ne (by decide)
  rcases fin3_cases (σ.1 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ.1 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ.1 2) with h2 | h2 | h2
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h2.symm) h02
  · exact absurd (h1.trans h2.symm) h12
  · rw [h0, h1, h2]
  · exact absurd (h0.trans h2.symm) h02
  · rw [h0, h1, h2]; exact (sort3_perm_eq (f 0) (f 1) (f 2)).1
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h0.trans h2.symm) h02
  · rw [h0, h1, h2]; exact (sort3_perm_eq (f 0) (f 1) (f 2)).2
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01
  · rw [h0, h1, h2]
    exact ((sort3_perm_eq (f 1) (f 0) (f 2)).1).trans (sort3_perm_eq (f 0) (f 1) (f 2)).2
  · exact absurd (h0.trans h2.symm) h02
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · rw [h0, h1, h2]
    exact ((sort3_perm_eq (f 0) (f 2) (f 1)).2).trans (sort3_perm_eq (f 0) (f 1) (f 2)).1
  · exact absurd (h0.trans h2.symm) h02
  · rw [h0, h1, h2]
    exact ((sort3_perm_eq (f 2) (f 0) (f 1)).1).trans
      (((sort3_perm_eq (f 0) (f 2) (f 1)).2).trans (sort3_perm_eq (f 0) (f 1) (f 2)).1)
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h0.trans h2.symm) h02
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01
  · exact absurd (h0.trans h1.symm) h01

lemma card_B3 : Fintype.card B3 = 48 := by decide

lemma card_stab_ofSorted (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (Finset.univ.filter fun σ : B3 => actZ σ (ofSortedNat (a, b, c)) = ofSortedNat (a, b, c)).card =
      stabCountSorted (a, b, c) := by
  set v := ofSortedNat (a, b, c)
  have hv_nn : ∀ i : Fin 3, 0 ≤ v i := by
    intro i; fin_cases i <;> dsimp only [v, ofSortedNat] <;> omega
  have hiff : ∀ σ : B3, actZ σ v = v ↔
      (∀ i : Fin 3, v (σ.1 i) = v i) ∧ (∀ i : Fin 3, σ.2 i = true → v i = 0) := by
    intro ⟨π, s⟩
    constructor
    · intro h
      have hi : ∀ i : Fin 3, (if s i = true then (-1 : ℤ) else 1) * v (π i) = v i :=
        fun i => congrFun h i
      refine ⟨fun i => ?_, fun i hsi => ?_⟩
      · have h_eq := hi i; have h1 := hv_nn i; have h2 := hv_nn (π i)
        dsimp only
        by_cases hs : s i = true <;> simp [hs] at h_eq <;> omega
      · have h_eq := hi i; have h1 := hv_nn i; have h2 := hv_nn (π i)
        dsimp only at hsi
        simp [hsi] at h_eq; omega
    · rintro ⟨hp, hs⟩
      ext i
      simp only [actZ]
      by_cases hsi : s i = true
      · simp [hsi, hp i, hs i hsi]
      · simp [hsi, hp i]
  have hprod : (Finset.univ.filter fun σ : B3 => actZ σ v = v) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => ∀ i : Fin 3, v (π i) = v i) ×ˢ
      (Finset.univ.filter fun s : Fin 3 → Bool => ∀ i : Fin 3, s i = true → v i = 0) := by
    ext ⟨π, s⟩
    simp [hiff]
  rw [hprod, Finset.card_product]
  have hsign : (Finset.univ.filter fun s : Fin 3 → Bool => ∀ i : Fin 3, s i = true → v i = 0).card =
      (if a == 0 then 2 else 1) * (if b == 0 then 2 else 1) * (if c == 0 then 2 else 1) := by
    have hbij : (Finset.univ.filter fun s : Fin 3 → Bool => ∀ i : Fin 3, s i = true → v i = 0).card =
        (Finset.univ.filter fun t : Bool × Bool × Bool =>
          (t.1 = true → a = 0) ∧ (t.2.1 = true → b = 0) ∧ (t.2.2 = true → c = 0)).card := by
      refine Finset.card_bij (fun s _ => (s 0, s 1, s 2)) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hs 0 h; dsimp only [v, ofSortedNat] at this; omega
        · have := hs 1 h; dsimp only [v, ofSortedNat] at this; omega
        · have := hs 2 h; dsimp only [v, ofSortedNat] at this; omega
      · intro s₁ _ s₂ _ h
        ext i; fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg (fun p => p.2.1) h
        · exact congrArg (fun p => p.2.2) h
      · intro ⟨b0, b1, b2⟩ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; fin_cases i <;> dsimp only [v, ofSortedNat] at hi ⊢
        · exact_mod_cast ht.1 hi
        · exact_mod_cast ht.2.1 hi
        · exact_mod_cast ht.2.2 hi
    rw [hbij]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [ha, hb, hc] <;> decide
  have hperm : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => ∀ i : Fin 3, v (π i) = v i).card =
      if a == b && b == c then 6 else if a == b || b == c then 2 else 1 := by
    have hcond : ∀ π : Equiv.Perm (Fin 3),
        (∀ i : Fin 3, v (π i) = v i) ↔
          (∀ i : Fin 3,
            (if π i = 0 then a else if π i = 1 then b else c) =
            (if i = 0 then a else if i = 1 then b else c)) := by
      intro π
      have hvi : ∀ j : Fin 3, v j = ((if j = 0 then a else if j = 1 then b else c : ℕ) : ℤ) := by
        intro j; fin_cases j <;> simp [v, ofSortedNat]
      constructor <;> intro h i
      · have hi := h i; rw [hvi (π i), hvi i] at hi; exact_mod_cast hi
      · rw [hvi (π i), hvi i]; exact_mod_cast h i
    simp_rw [hcond]
    by_cases hab' : a = b <;> by_cases hbc' : b = c
    · subst hab'; subst hbc'; simp; decide
    · subst hab'
      have hne : a ≠ c := hbc'
      have hbeq : (a == c) = false := beq_false_of_ne hne
      simp only [beq_self_eq_true, hbeq, Bool.and_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
          ∀ i : Fin 3, (if π i = 0 then a else if π i = 1 then a else c) =
            (if i = 0 then a else if i = 1 then a else c)) =
          Finset.univ.filter fun π : Equiv.Perm (Fin 3) => π 2 = 2 := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; have h2 := h 2; simp only [Fin.reduceEq, ↓reduceIte] at h2
          rcases fin3_cases (π 2) with hp2 | hp2 | hp2
          · rw [hp2] at h2; simp at h2; exact absurd h2 hne
          · rw [hp2] at h2; simp at h2; exact absurd h2 hne
          · exact hp2
        · intro h2 i; rcases fin3_cases i with rfl | rfl | rfl
          · have h02 : π 0 ≠ 2 := fun h => absurd (π.injective (h.trans h2.symm)) (by decide)
            rcases fin3_cases (π 0) with hp0 | hp0 | hp0 <;> simp [hp0] at h02 ⊢
          · have h12 : π 1 ≠ 2 := fun h => absurd (π.injective (h.trans h2.symm)) (by decide)
            rcases fin3_cases (π 1) with hp1 | hp1 | hp1 <;> simp [hp1] at h12 ⊢
          · simp [h2]
      rw [hset]; decide
    · subst hbc'
      have hne : a ≠ b := hab'
      have hbeq : (a == b) = false := beq_false_of_ne hne
      simp only [hbeq, beq_self_eq_true, Bool.false_and, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
      have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
          ∀ i : Fin 3, (if π i = 0 then a else if π i = 1 then b else b) =
            (if i = 0 then a else if i = 1 then b else b)) =
          Finset.univ.filter fun π : Equiv.Perm (Fin 3) => π 0 = 0 := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; have h0 := h 0; simp only [↓reduceIte] at h0
          rcases fin3_cases (π 0) with hp0 | hp0 | hp0
          · exact hp0
          · rw [hp0] at h0; simp at h0; exact absurd h0.symm hne
          · rw [hp0] at h0; simp at h0; exact absurd h0.symm hne
        · intro h0 i; rcases fin3_cases i with rfl | rfl | rfl
          · simp [h0]
          · have h10 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
            rcases fin3_cases (π 1) with hp1 | hp1 | hp1 <;> simp [hp1] at h10 ⊢
          · have h20 : π 2 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
            rcases fin3_cases (π 2) with hp2 | hp2 | hp2 <;> simp [hp2] at h20 ⊢
      rw [hset]; decide
    · have hac : a ≠ c := by omega
      have hbeq1 : (a == b) = false := beq_false_of_ne hab'
      have hbeq2 : (b == c) = false := beq_false_of_ne hbc'
      simp only [hbeq1, hbeq2, Bool.false_and, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
      have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
          ∀ i : Fin 3, (if π i = 0 then a else if π i = 1 then b else c) =
            (if i = 0 then a else if i = 1 then b else c)) =
          Finset.univ.filter fun π : Equiv.Perm (Fin 3) => π = 1 := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; ext i; rcases fin3_cases i with rfl | rfl | rfl
          · have h0 := h 0; simp only [↓reduceIte] at h0
            rcases fin3_cases (π 0) with hp0 | hp0 | hp0
            · simp [hp0]
            · rw [hp0] at h0; simp at h0; exact absurd h0.symm hab'
            · rw [hp0] at h0; simp at h0; exact absurd h0.symm hac
          · have h1 := h 1; simp only [Fin.reduceEq, ↓reduceIte] at h1
            rcases fin3_cases (π 1) with hp1 | hp1 | hp1
            · rw [hp1] at h1; simp at h1; exact absurd h1 hab'
            · simp [hp1]
            · rw [hp1] at h1; simp at h1; exact absurd h1.symm hbc'
          · have h2 := h 2; simp only [Fin.reduceEq, ↓reduceIte] at h2
            rcases fin3_cases (π 2) with hp2 | hp2 | hp2
            · rw [hp2] at h2; simp at h2; exact absurd h2 hac
            · rw [hp2] at h2; simp at h2; exact absurd h2 hbc'
            · simp [hp2]
        · intro h1; subst h1; intro i; rfl
      rw [hset]; decide
  rw [hperm, hsign]
  unfold stabCountSorted
  ring

lemma B3_eq_of_actZ_eq {σ₁ σ₂ : B3} (h : ∀ g : Mode, actZ σ₁ g = actZ σ₂ g) : σ₁ = σ₂ := by
  have hperm : σ₁.1 = σ₂.1 := by
    refine Equiv.ext fun i => ?_
    by_contra hne
    let e : Mode := fun j => if j = σ₁.1 i then 1 else 0
    have hi := congrFun (h e) i
    have hne' : σ₂.1 i ≠ σ₁.1 i := fun he => hne he.symm
    simp only [actZ, e, ↓reduceIte, ite_eq_right_iff.mpr (fun he => absurd he hne'),
      mul_one, mul_zero] at hi
    by_cases hs : σ₁.2 i = true <;> simp [hs] at hi
  have hsign : σ₁.2 = σ₂.2 := by
    ext i
    let e : Mode := fun _ => 1
    have hi := congrFun (h e) i
    simp only [actZ, e, mul_one] at hi
    by_cases h1i : σ₁.2 i = true <;> by_cases h2i : σ₂.2 i = true <;> simp [h1i, h2i] at hi ⊢
  exact Prod.ext hperm hsign

lemma card_fiber_eq_stab (d q : Mode) (hs : sortAbsZ d = sortAbsZ q) :
    (Finset.univ.filter fun σ : B3 => actZ σ d = q).card = stabCountSorted (sortAbsZ q) := by
  obtain ⟨τ₁, hτ₁⟩ := exists_actZ_to_sorted d
  obtain ⟨τ₂, hτ₂⟩ := exists_actZ_to_sorted q
  rw [hs] at hτ₁
  have hbij : (Finset.univ.filter fun σ : B3 => actZ σ d = q).card =
      (Finset.univ.filter fun ρ : B3 =>
        actZ ρ (ofSortedNat (sortAbsZ q)) = ofSortedNat (sortAbsZ q)).card := by
    refine Finset.card_bij (fun σ _ => B3_mul (B3_mul τ₂ σ) (B3_inv τ₁)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [actZ_mul, actZ_mul]
      conv_lhs => arg 2; arg 2; arg 2; rw [← hτ₁]
      rw [actZ_inv_left, hσ, hτ₂]
    · intro σ₁ _ σ₂ _ heq
      refine B3_eq_of_actZ_eq fun g => ?_
      have h1 := congrFun (congrArg actZ heq) (actZ τ₁ g)
      rw [actZ_mul, actZ_mul, actZ_inv_left, actZ_mul, actZ_mul, actZ_inv_left] at h1
      have h2 := congrArg (actZ (B3_inv τ₂)) h1
      rwa [actZ_inv_left, actZ_inv_left] at h2
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨B3_mul (B3_inv τ₂) (B3_mul ρ τ₁), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [actZ_mul, actZ_mul, hτ₁, hρ, ← hτ₂, actZ_inv_left]
      · refine B3_eq_of_actZ_eq fun g => ?_
        rw [actZ_mul, actZ_mul, actZ_mul, actZ_mul, actZ_inv_right, actZ_inv_right]
  rw [hbij]
  have hle := sort3_le (q 0).natAbs (q 1).natAbs (q 2).natAbs
  exact card_stab_ofSorted (sortAbsZ q).1 (sortAbsZ q).2.1 (sortAbsZ q).2.2 hle.1 hle.2

/-! ## 4. Voronoi wedge reduction and tail bound -/

def inWedge (z : Fin 3 → ℝ) : Prop :=
  0 ≤ z 2 ∧ z 2 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 0 + z 1 ≤ 1

lemma exists_wedge_reduction (p : Fin 3 → ℝ) :
    ∃ (g₀ : Mode) (σ : B3), isEven g₀ ∧ inWedge (actR σ (fun i => p i - (g₀ i : ℝ))) := by
  let a : Mode := fun i => ⌊p i + 1 / 2⌋
  let r : Fin 3 → ℝ := fun i => p i - (a i : ℝ)
  have hr_abs : ∀ i : Fin 3, |r i| ≤ 1 / 2 := by
    intro i
    have h1 : (a i : ℝ) ≤ p i + 1 / 2 := Int.floor_le (p i + 1 / 2)
    have h2 : p i + 1 / 2 < (a i : ℝ) + 1 := Int.lt_floor_add_one (p i + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  have hex_g0 : ∃ g₀ : Mode, isEven g₀ ∧
      (∀ i : Fin 3, |p i - (g₀ i : ℝ)| ≤ 1) ∧
      (∀ i j : Fin 3, i ≠ j → |p i - (g₀ i : ℝ)| + |p j - (g₀ j : ℝ)| ≤ 1) := by
    by_cases hev : isEven a
    · refine ⟨a, hev, fun i => by linarith [hr_abs i], fun i j _ => by linarith [hr_abs i, hr_abs j]⟩
    · have hex_max : ∃ i₀ : Fin 3, ∀ j : Fin 3, |r j| ≤ |r i₀| := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |r i|)
          ⟨0, Finset.mem_univ 0⟩
        exact ⟨i₀, fun j => hi₀ j (Finset.mem_univ j)⟩
      rcases hex_max with ⟨i₀, hi₀⟩
      let g₀ : Mode := fun i =>
        if i = i₀ then (if 0 ≤ r i₀ then a i₀ + 1 else a i₀ - 1) else a i
      have hg0_even : isEven g₀ := by
        simp only [isEven] at hev ⊢
        rcases fin3_cases i₀ with rfl | rfl | rfl <;>
          simp only [g₀, ↓reduceIte, Fin.reduceEq] <;> split_ifs <;> omega
      have hdiff_i0 : |p i₀ - (g₀ i₀ : ℝ)| = 1 - |r i₀| := by
        simp only [g₀, ↓reduceIte]
        split_ifs with h0
        · rw [abs_of_nonneg h0]; push_cast
          have : p i₀ - ((a i₀ : ℝ) + 1) = r i₀ - 1 := by simp [r]; ring
          rw [this, abs_of_nonpos (by linarith [hr_abs i₀, abs_of_nonneg h0])]
          ring
        · push Not at h0
          rw [abs_of_neg h0]; push_cast
          have : p i₀ - ((a i₀ : ℝ) - 1) = r i₀ + 1 := by simp [r]; ring
          rw [this, abs_of_nonneg (by linarith [hr_abs i₀, abs_of_neg h0])]
          ring
      have hdiff_ne : ∀ j : Fin 3, j ≠ i₀ → |p j - (g₀ j : ℝ)| = |r j| := by
        intro j hj; simp [g₀, hj, r]
      refine ⟨g₀, hg0_even, ?_, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi; rw [hdiff_i0]; linarith [abs_nonneg (r i)]
        · rw [hdiff_ne i hi]; linarith [hr_abs i]
      · intro i j hij
        by_cases hi : i = i₀
        · subst hi; rw [hdiff_i0, hdiff_ne j hij.symm]; linarith [hi₀ j]
        · by_cases hj : j = i₀
          · subst hj; rw [hdiff_i0, hdiff_ne i hi]; linarith [hi₀ i]
          · rw [hdiff_ne i hi, hdiff_ne j hj]; linarith [hr_abs i, hr_abs j]
  rcases hex_g0 with ⟨g₀, hg0_even, hu1, hu2⟩
  let u : Fin 3 → ℝ := fun i => p i - (g₀ i : ℝ)
  have hex_perm : ∃ π : Equiv.Perm (Fin 3),
      |u (π 2)| ≤ |u (π 1)| ∧ |u (π 1)| ≤ |u (π 0)| := by
    by_cases h01 : |u 1| ≤ |u 0|
    · by_cases h12 : |u 2| ≤ |u 1|
      · exact ⟨1, by simp [h01, h12]⟩
      · by_cases h02 : |u 2| ≤ |u 0|
        · let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
          have e0 : π 0 = 0 := by decide
          have e1 : π 1 = 2 := by decide
          have e2 : π 2 = 1 := by decide
          exact ⟨π, by rw [e0, e1, e2]; exact ⟨le_of_not_ge h12, h02⟩⟩
        · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
          have e0 : π 0 = 2 := by decide
          have e1 : π 1 = 0 := by decide
          have e2 : π 2 = 1 := by decide
          exact ⟨π, by rw [e0, e1, e2]; exact ⟨h01, le_of_not_ge h02⟩⟩
    · by_cases h02 : |u 2| ≤ |u 0|
      · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have e0 : π 0 = 1 := by decide
        have e1 : π 1 = 0 := by decide
        have e2 : π 2 = 2 := by decide
        exact ⟨π, by rw [e0, e1, e2]; exact ⟨h02, le_of_not_ge h01⟩⟩
      · by_cases h12 : |u 2| ≤ |u 1|
        · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
          have e0 : π 0 = 1 := by decide
          have e1 : π 1 = 2 := by decide
          have e2 : π 2 = 0 := by decide
          exact ⟨π, by rw [e0, e1, e2]; exact ⟨le_of_not_ge h02, h12⟩⟩
        · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
          have e0 : π 0 = 2 := by decide
          have e1 : π 1 = 1 := by decide
          have e2 : π 2 = 0 := by decide
          exact ⟨π, by rw [e0, e1, e2]; exact ⟨le_of_not_ge h01, le_of_not_ge h12⟩⟩
  rcases hex_perm with ⟨π, hπ1, hπ2⟩
  let s : Fin 3 → Bool := fun i => decide (u (π i) < 0)
  have hact_abs : ∀ i : Fin 3, actR (π, s) u i = |u (π i)| := by
    intro i
    simp only [actR, s]
    by_cases hneg : u (π i) < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (le_of_not_gt hneg)]
  refine ⟨g₀, (π, s), hg0_even, ?_⟩
  change inWedge (actR (π, s) u)
  simp only [inWedge, hact_abs]
  exact ⟨abs_nonneg _, hπ1, hπ2, hu1 (π 0), hu2 (π 0) (π 1) (π.injective.ne (by decide))⟩

lemma wedge_norm_sq_le_one {z : Fin 3 → ℝ} (hz : inWedge z) :
    z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ 1 := by
  nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]

lemma wedge_tail_gt_lower {z : Fin 3 → ℝ} (hz : inWedge z) (g : Mode) (heven : isEven g)
    (hbig : 16 < g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) :
    (19 / 2 : ℝ) < (z 0 + (g 0 : ℝ)) ^ 2 + (z 1 + (g 1 : ℝ)) ^ 2 + (z 2 + (g 2 : ℝ)) ^ 2 := by
  have hG_even : (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) % 2 = 0 := by
    simp only [isEven] at heven
    have hsq : ∀ x : ℤ, (x ^ 2) % 2 = x % 2 := fun x => by
      rw [sq, Int.mul_emod]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have h0 := hsq (g 0); have h1 := hsq (g 1); have h2 := hsq (g 2)
    omega
  have hG18 : (18 : ℝ) ≤ (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 + (g 2 : ℝ) ^ 2 := by
    have : (18 : ℤ) ≤ g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 := by omega
    exact_mod_cast this
  set G : ℝ := (g 0 : ℝ) ^ 2 + (g 1 : ℝ) ^ 2 + (g 2 : ℝ) ^ 2
  set Z2 : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
  set D : ℝ := z 0 * (g 0 : ℝ) + z 1 * (g 1 : ℝ) + z 2 * (g 2 : ℝ)
  have hZ1 : Z2 ≤ 1 := wedge_norm_sq_le_one hz
  have hZ0 : 0 ≤ Z2 := by positivity
  have hCS : D ^ 2 ≤ Z2 * G := by
    have hdiff : Z2 * G - D ^ 2 =
        (z 0 * (g 1 : ℝ) - z 1 * (g 0 : ℝ)) ^ 2 +
        (z 0 * (g 2 : ℝ) - z 2 * (g 0 : ℝ)) ^ 2 +
        (z 1 * (g 2 : ℝ) - z 2 * (g 1 : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (z 0 * (g 1 : ℝ) - z 1 * (g 0 : ℝ)),
               sq_nonneg (z 0 * (g 2 : ℝ) - z 2 * (g 0 : ℝ)),
               sq_nonneg (z 1 * (g 2 : ℝ) - z 2 * (g 1 : ℝ))]
  have hD_sq : 4 * D ^ 2 ≤ 4 * G := by nlinarith
  have hquad : 4 * G < (G - 19 / 2) ^ 2 := by nlinarith
  have hlin : -(G - 19 / 2) < 2 * D := by nlinarith
  have hexp : (z 0 + (g 0 : ℝ)) ^ 2 + (z 1 + (g 1 : ℝ)) ^ 2 + (z 2 + (g 2 : ℝ)) ^ 2 =
      Z2 + 2 * D + G := by ring
  linarith

/-! ## 5. BoxTree soundness for empty-lattice bounds -/

def natTripleToMode (p : ℕ × ℕ × ℕ) : Mode := fun i =>
  match i with
  | ⟨0, _⟩ => (p.1 : ℤ) - 4
  | ⟨1, _⟩ => (p.2.1 : ℤ) - 4
  | ⟨2, _⟩ => (p.2.2 : ℤ) - 4

lemma natTripleToMode_injective : Function.Injective natTripleToMode := by
  intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h0 : (a1 : ℤ) - 4 = (a2 : ℤ) - 4 := congrFun h 0
  have h1 : (b1 : ℤ) - 4 = (b2 : ℤ) - 4 := congrFun h 1
  have h2 : (c1 : ℤ) - 4 = (c2 : ℤ) - 4 := congrFun h 2
  have : a1 = a2 := by omega
  have : b1 = b2 := by omega
  have : c1 = c2 := by omega
  simp_all

lemma minDistSq_le_sq {D lo hi a : ℕ} (hD : 0 < D) {z : ℝ}
    (hlo : (lo : ℝ) / D ≤ z) (hhi : z ≤ (hi : ℝ) / D) :
    (minDistSq (lo + a * D) (hi + a * D) (4 * D) : ℝ) / (D : ℝ) ^ 2 ≤
      (z + ((a : ℤ) - 4 : ℝ)) ^ 2 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ (sq_pos_of_pos hDpos)]
  set u : ℝ := (z + ((a : ℤ) - 4 : ℝ)) * (D : ℝ)
  have hu_sq : (z + ((a : ℤ) - 4 : ℝ)) ^ 2 * (D : ℝ) ^ 2 = u ^ 2 := by ring
  rw [hu_sq]
  have hlo' : ((lo + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ) ≤ u := by
    have : (lo : ℝ) ≤ z * D := (div_le_iff₀ hDpos).mp hlo
    push_cast [u]; linarith
  have hhi' : u ≤ ((hi + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ) := by
    have : z * D ≤ (hi : ℝ) := (le_div_iff₀ hDpos).mp hhi
    push_cast [u]; linarith
  unfold minDistSq
  split_ifs with hc1 hc2
  · have hcast : (((lo + a * D - 4 * D) * (lo + a * D - 4 * D) : ℕ) : ℝ) =
        (((lo + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub hc1]; ring
    rw [hcast]
    have hnn : (0 : ℝ) ≤ ((lo + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ) := by
      have : ((4 * D : ℕ) : ℝ) ≤ ((lo + a * D : ℕ) : ℝ) := by exact_mod_cast hc1
      linarith
    nlinarith
  · have hcast : (((4 * D - (hi + a * D)) * (4 * D - (hi + a * D)) : ℕ) : ℝ) =
        (((4 * D : ℕ) : ℝ) - ((hi + a * D : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub hc2]; ring
    rw [hcast]
    have hnn : (0 : ℝ) ≤ ((4 * D : ℕ) : ℝ) - ((hi + a * D : ℕ) : ℝ) := by
      have : ((hi + a * D : ℕ) : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by exact_mod_cast hc2
      linarith
    nlinarith
  · simp [sq_nonneg]

lemma sq_le_maxDistSq {D lo hi a : ℕ} (hD : 0 < D) {z : ℝ}
    (hlo : (lo : ℝ) / D ≤ z) (hhi : z ≤ (hi : ℝ) / D) :
    (z + ((a : ℤ) - 4 : ℝ)) ^ 2 ≤
      (maxDistSq (lo + a * D) (hi + a * D) (4 * D) : ℝ) / (D : ℝ) ^ 2 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ (sq_pos_of_pos hDpos)]
  set u : ℝ := (z + ((a : ℤ) - 4 : ℝ)) * (D : ℝ)
  have hu_sq : (z + ((a : ℤ) - 4 : ℝ)) ^ 2 * (D : ℝ) ^ 2 = u ^ 2 := by ring
  rw [hu_sq]
  have hlo' : ((lo + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ) ≤ u := by
    have : (lo : ℝ) ≤ z * D := (div_le_iff₀ hDpos).mp hlo
    push_cast [u]; linarith
  have hhi' : u ≤ ((hi + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ) := by
    have : z * D ≤ (hi : ℝ) := (le_div_iff₀ hDpos).mp hhi
    push_cast [u]; linarith
  unfold maxDistSq
  set d1 := if 4 * D ≤ lo + a * D then lo + a * D - 4 * D else 4 * D - (lo + a * D)
  set d2 := if 4 * D ≤ hi + a * D then hi + a * D - 4 * D else 4 * D - (hi + a * D)
  have hd1 : (d1 : ℝ) ^ 2 = (((lo + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ)) ^ 2 := by
    dsimp only [d1]; split_ifs with h
    · rw [Nat.cast_sub h]
    · push Not at h; rw [Nat.cast_sub (le_of_lt h)]; ring
  have hd2 : (d2 : ℝ) ^ 2 = (((hi + a * D : ℕ) : ℝ) - ((4 * D : ℕ) : ℝ)) ^ 2 := by
    dsimp only [d2]; split_ifs with h
    · rw [Nat.cast_sub h]
    · push Not at h; rw [Nat.cast_sub (le_of_lt h)]; ring
  have hmax : max (d1 * d1 : ℝ) (d2 * d2 : ℝ) = ((max (d1 * d1) (d2 * d2) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [← hmax, le_max_iff]
  have h1 : (d1 * d1 : ℝ) = (d1 : ℝ) ^ 2 := by ring
  have h2 : (d2 * d2 : ℝ) = (d2 : ℝ) ^ 2 := by ring
  rw [h1, h2, hd1, hd2]
  by_cases hu0 : 0 ≤ u
  · right; nlinarith
  · left; nlinarith

lemma checkBoxTree_sound (D : ℕ) (hD : 0 < D)
    (checkLeaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (P : (Fin 3 → ℝ) → Prop)
    (hleaf : ∀ x0 x1 y0 y1 z0 z1, checkLeaf x0 x1 y0 y1 z0 z1 = true →
      ∀ z : Fin 3 → ℝ,
        (x0 : ℝ) / D ≤ z 0 → z 0 ≤ (x1 : ℝ) / D →
        (y0 : ℝ) / D ≤ z 1 → z 1 ≤ (y1 : ℝ) / D →
        (z0 : ℝ) / D ≤ z 2 → z 2 ≤ (z1 : ℝ) / D → P z) :
    ∀ (t : BoxTree) (x0 x1 y0 y1 z0 z1 : ℕ),
      checkBoxTree D checkLeaf t x0 x1 y0 y1 z0 z1 = true →
      ∀ z : Fin 3 → ℝ, inWedge z →
        (x0 : ℝ) / D ≤ z 0 → z 0 ≤ (x1 : ℝ) / D →
        (y0 : ℝ) / D ≤ z 1 → z 1 ≤ (y1 : ℝ) / D →
        (z0 : ℝ) / D ≤ z 2 → z 2 ≤ (z1 : ℝ) / D → P z := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  intro t
  induction t with
  | empty =>
      intro x0 x1 y0 y1 z0 z1 hok z hw hx0 hx1 hy0 hy1 hz0 hz1
      simp only [checkBoxTree, Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with (h | h) | h
      · have : (y1 : ℝ) / D < (z0 : ℝ) / D := div_lt_div_of_pos_right (by exact_mod_cast h) hDpos
        linarith [hw.2.1]
      · have : (x1 : ℝ) / D < (y0 : ℝ) / D := div_lt_div_of_pos_right (by exact_mod_cast h) hDpos
        linarith [hw.2.2.1]
      · have hgt : (1 : ℝ) < (x0 : ℝ) / D + (y0 : ℝ) / D := by
          rw [← add_div, lt_div_iff₀ hDpos, one_mul]; exact_mod_cast h
        linarith [hw.2.2.2.2]
  | leaf =>
      intro x0 x1 y0 y1 z0 z1 hok z _ hx0 hx1 hy0 hy1 hz0 hz1
      exact hleaf x0 x1 y0 y1 z0 z1 hok z hx0 hx1 hy0 hy1 hz0 hz1
  | split ax l r ihl ihr =>
      intro x0 x1 y0 y1 z0 z1 hok z hw hx0 hx1 hy0 hy1 hz0 hz1
      fin_cases ax
      · simp only [checkBoxTree, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨_, hl⟩, hr⟩
        by_cases hmid : z 0 ≤ (((x0 + x1) / 2 : ℕ) : ℝ) / D
        · exact ihl x0 ((x0 + x1) / 2) y0 y1 z0 z1 hl z hw hx0 hmid hy0 hy1 hz0 hz1
        · exact ihr ((x0 + x1) / 2) x1 y0 y1 z0 z1 hr z hw (le_of_not_ge hmid) hx1 hy0 hy1 hz0 hz1
      · simp only [checkBoxTree, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨_, hl⟩, hr⟩
        by_cases hmid : z 1 ≤ (((y0 + y1) / 2 : ℕ) : ℝ) / D
        · exact ihl x0 x1 y0 ((y0 + y1) / 2) z0 z1 hl z hw hx0 hx1 hy0 hmid hz0 hz1
        · exact ihr x0 x1 ((y0 + y1) / 2) y1 z0 z1 hr z hw hx0 hx1 (le_of_not_ge hmid) hy1 hz0 hz1
      · simp only [checkBoxTree, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨_, hl⟩, hr⟩
        by_cases hmid : z 2 ≤ (((z0 + z1) / 2 : ℕ) : ℝ) / D
        · exact ihl x0 x1 y0 y1 z0 ((z0 + z1) / 2) hl z hw hx0 hx1 hy0 hy1 hz0 hmid
        · exact ihr x0 x1 y0 y1 ((z0 + z1) / 2) z1 hr z hw hx0 hx1 hy0 hy1 (le_of_not_ge hmid) hz1

lemma upper_wedge_count {z : Fin 3 → ℝ} (hw : inWedge z) :
    68 ≤ (pts16Nat.toFinset.filter fun p =>
      ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 ≤ 219 / 20).card := by
  have hleaf : ∀ x0 x1 y0 y1 z0 z1, checkUpperLeaf x0 x1 y0 y1 z0 z1 = true →
      ∀ w : Fin 3 → ℝ,
        (x0 : ℝ) / 16 ≤ w 0 → w 0 ≤ (x1 : ℝ) / 16 →
        (y0 : ℝ) / 16 ≤ w 1 → w 1 ≤ (y1 : ℝ) / 16 →
        (z0 : ℝ) / 16 ≤ w 2 → w 2 ≤ (z1 : ℝ) / 16 →
        68 ≤ (pts16Nat.toFinset.filter fun p =>
          ∑ i : Fin 3, (w i + (natTripleToMode p i : ℝ)) ^ 2 ≤ 219 / 20).card := by
    intro x0 x1 y0 y1 z0 z1 hok w hx0 hx1 hy0 hy1 hz0 hz1
    simp only [checkUpperLeaf, decide_eq_true_eq] at hok
    let pred : ℕ × ℕ × ℕ → Bool := fun (a, b, c) =>
      20 * (maxDistSq (x0 + a * 16) (x1 + a * 16) 64 +
            maxDistSq (y0 + b * 16) (y1 + b * 16) 64 +
            maxDistSq (z0 + c * 16) (z1 + c * 16) 64) ≤ 219 * 256
    have hcount_eq : pts16Nat.countP pred = (pts16Nat.toFinset.filter fun p => pred p = true).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (pts16Nat_nodup.filter pred)]
      congr 1; ext p; simp
    rw [hcount_eq] at hok
    refine hok.trans (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rcases p with ⟨a, b, c⟩
    have hpred : 20 * (maxDistSq (x0 + a * 16) (x1 + a * 16) 64 +
        maxDistSq (y0 + b * 16) (y1 + b * 16) 64 +
        maxDistSq (z0 + c * 16) (z1 + c * 16) 64) ≤ 219 * 256 := by
      simpa [pred] using hp.2
    have h0 := sq_le_maxDistSq (D := 16) (by omega) hx0 hx1 (a := a)
    have h1 := sq_le_maxDistSq (D := 16) (by omega) hy0 hy1 (a := b)
    have h2 := sq_le_maxDistSq (D := 16) (by omega) hz0 hz1 (a := c)
    have hpredR : (20 : ℝ) * ((maxDistSq (x0 + a * 16) (x1 + a * 16) 64 : ℝ) +
        (maxDistSq (y0 + b * 16) (y1 + b * 16) 64 : ℝ) +
        (maxDistSq (z0 + c * 16) (z1 + c * 16) 64 : ℝ)) ≤ 219 * 256 := by exact_mod_cast hpred
    rw [Fin.sum_univ_three]
    change (w 0 + (((a : ℤ) - 4 : ℤ) : ℝ)) ^ 2 + (w 1 + (((b : ℤ) - 4 : ℤ) : ℝ)) ^ 2 +
        (w 2 + (((c : ℤ) - 4 : ℤ) : ℝ)) ^ 2 ≤ 219 / 20
    push_cast at h0 h1 h2 ⊢
    linarith
  exact checkBoxTree_sound 16 (by omega) checkUpperLeaf _ hleaf upperTree 0 16 0 8 0 8
    upperTree_ok z hw (by linarith [hw.1, hw.2.1, hw.2.2.1]) (by norm_num; exact hw.2.2.2.1)
    (by linarith [hw.1, hw.2.1]) (by norm_num; linarith [hw.2.2.1, hw.2.2.2.2])
    (by linarith [hw.1]) (by norm_num; linarith [hw.2.1, hw.2.2.1, hw.2.2.2.2])

lemma lower_wedge_count {z : Fin 3 → ℝ} (hw : inWedge z) :
    (pts16Nat.toFinset.filter fun p =>
      ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 < 19 / 2).card ≤ 68 := by
  have hleaf : ∀ x0 x1 y0 y1 z0 z1, checkLowerLeaf x0 x1 y0 y1 z0 z1 = true →
      ∀ w : Fin 3 → ℝ,
        (x0 : ℝ) / 32 ≤ w 0 → w 0 ≤ (x1 : ℝ) / 32 →
        (y0 : ℝ) / 32 ≤ w 1 → w 1 ≤ (y1 : ℝ) / 32 →
        (z0 : ℝ) / 32 ≤ w 2 → w 2 ≤ (z1 : ℝ) / 32 →
        (pts16Nat.toFinset.filter fun p =>
          ∑ i : Fin 3, (w i + (natTripleToMode p i : ℝ)) ^ 2 < 19 / 2).card ≤ 68 := by
    intro x0 x1 y0 y1 z0 z1 hok w hx0 hx1 hy0 hy1 hz0 hz1
    simp only [checkLowerLeaf, decide_eq_true_eq] at hok
    let pred : ℕ × ℕ × ℕ → Bool := fun (a, b, c) =>
      2 * (minDistSq (x0 + a * 32) (x1 + a * 32) 128 +
           minDistSq (y0 + b * 32) (y1 + b * 32) 128 +
           minDistSq (z0 + c * 32) (z1 + c * 32) 128) < 19 * 1024
    have hcount_eq : pts16Nat.countP pred = (pts16Nat.toFinset.filter fun p => pred p = true).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (pts16Nat_nodup.filter pred)]
      congr 1; ext p; simp
    rw [hcount_eq] at hok
    refine le_trans (Finset.card_le_card fun p hp => ?_) hok
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rcases p with ⟨a, b, c⟩
    have h0 := minDistSq_le_sq (D := 32) (by omega) hx0 hx1 (a := a)
    have h1 := minDistSq_le_sq (D := 32) (by omega) hy0 hy1 (a := b)
    have h2 := minDistSq_le_sq (D := 32) (by omega) hz0 hz1 (a := c)
    have hsum : (minDistSq (x0 + a * 32) (x1 + a * 32) 128 : ℝ) / 32 ^ 2 +
        (minDistSq (y0 + b * 32) (y1 + b * 32) 128 : ℝ) / 32 ^ 2 +
        (minDistSq (z0 + c * 32) (z1 + c * 32) 128 : ℝ) / 32 ^ 2 < 19 / 2 := by
      have hlt := hp.2
      rw [Fin.sum_univ_three] at hlt
      change (w 0 + (((a : ℤ) - 4 : ℤ) : ℝ)) ^ 2 + (w 1 + (((b : ℤ) - 4 : ℤ) : ℝ)) ^ 2 +
          (w 2 + (((c : ℤ) - 4 : ℤ) : ℝ)) ^ 2 < 19 / 2 at hlt
      push_cast at h0 h1 h2 hlt
      linarith
    have hltN : 2 * (minDistSq (x0 + a * 32) (x1 + a * 32) 128 +
        minDistSq (y0 + b * 32) (y1 + b * 32) 128 +
        minDistSq (z0 + c * 32) (z1 + c * 32) 128) < 19 * 1024 := by
      have hR : ((2 * (minDistSq (x0 + a * 32) (x1 + a * 32) 128 +
          minDistSq (y0 + b * 32) (y1 + b * 32) 128 +
          minDistSq (z0 + c * 32) (z1 + c * 32) 128) : ℕ) : ℝ) < ((19 * 1024 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    simpa [pred] using hltN
  exact checkBoxTree_sound 32 (by omega) checkLowerLeaf _ hleaf lowerTree 0 32 0 16 0 16
    lowerTree_ok z hw (by linarith [hw.1, hw.2.1, hw.2.2.1]) (by norm_num; exact hw.2.2.2.1)
    (by linarith [hw.1, hw.2.1]) (by norm_num; linarith [hw.2.2.1, hw.2.2.2.2])
    (by linarith [hw.1]) (by norm_num; linarith [hw.2.1, hw.2.2.1, hw.2.2.2.2])

lemma mem_pts16_of_sq_lt_lower {z : Fin 3 → ℝ} (hw : inWedge z) (g : Mode) (heven : isEven g)
    (hlt : ∑ i : Fin 3, (z i + (g i : ℝ)) ^ 2 < 19 / 2) :
    ∃ p ∈ pts16Nat, natTripleToMode p = g := by
  have hsmall : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 ≤ 16 := by
    by_contra hbig
    push Not at hbig
    have hgt := wedge_tail_gt_lower hw g heven hbig
    simp only [Fin.sum_univ_three] at hlt
    linarith
  have h0b : -4 ≤ g 0 ∧ g 0 ≤ 4 := by
    have : g 0 ^ 2 ≤ 16 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
    exact ⟨by nlinarith, by nlinarith⟩
  have h1b : -4 ≤ g 1 ∧ g 1 ≤ 4 := by
    have : g 1 ^ 2 ≤ 16 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 2)]
    exact ⟨by nlinarith, by nlinarith⟩
  have h2b : -4 ≤ g 2 ∧ g 2 ≤ 4 := by
    have : g 2 ^ 2 ≤ 16 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    exact ⟨by nlinarith, by nlinarith⟩
  let a : Fin 9 := ⟨(g 0 + 4).toNat, by omega⟩
  let b : Fin 9 := ⟨(g 1 + 4).toNat, by omega⟩
  let c : Fin 9 := ⟨(g 2 + 4).toNat, by omega⟩
  have ha : (a.val : ℤ) - 4 = g 0 := by simp [a]; omega
  have hb : (b.val : ℤ) - 4 = g 1 := by simp [b]; omega
  have hc : (c.val : ℤ) - 4 = g 2 := by simp [c]; omega
  have hev_nat : (a.val + b.val + c.val) % 2 = 0 := by
    simp only [isEven] at heven; omega
  have hsq_nat : absDiffNat a.val 4 * absDiffNat a.val 4 +
      absDiffNat b.val 4 * absDiffNat b.val 4 +
      absDiffNat c.val 4 * absDiffNat c.val 4 ≤ 16 := by
    have hda : (absDiffNat a.val 4 : ℤ) ^ 2 = g 0 ^ 2 := by
      unfold absDiffNat; split_ifs with h
      · rw [Int.ofNat_sub h]; push_cast; nlinarith [ha]
      · push Not at h; rw [Int.ofNat_sub (le_of_lt h)]; push_cast; nlinarith [ha]
    have hdb : (absDiffNat b.val 4 : ℤ) ^ 2 = g 1 ^ 2 := by
      unfold absDiffNat; split_ifs with h
      · rw [Int.ofNat_sub h]; push_cast; nlinarith [hb]
      · push Not at h; rw [Int.ofNat_sub (le_of_lt h)]; push_cast; nlinarith [hb]
    have hdc : (absDiffNat c.val 4 : ℤ) ^ 2 = g 2 ^ 2 := by
      unfold absDiffNat; split_ifs with h
      · rw [Int.ofNat_sub h]; push_cast; nlinarith [hc]
      · push Not at h; rw [Int.ofNat_sub (le_of_lt h)]; push_cast; nlinarith [hc]
    have : ((absDiffNat a.val 4 * absDiffNat a.val 4 +
        absDiffNat b.val 4 * absDiffNat b.val 4 +
        absDiffNat c.val 4 * absDiffNat c.val 4 : ℕ) : ℤ) ≤ 16 := by
      push_cast; nlinarith
    exact_mod_cast this
  refine ⟨(a.val, b.val, c.val), pts16Nat_complete a b c hev_nat hsq_nat, ?_⟩
  ext i; fin_cases i <;> dsimp only [natTripleToMode] <;> assumption

/-! ## 6. Supported transverse subspaces and `minMax` bounds -/

def transAmp (k : Coordinates) (m : Mode) : Submodule ℂ Amplitude :=
  LinearMap.ker (∑ i : Fin 3, wavevector k m i • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i)

lemma finrank_transAmp_ne_zero (k : Coordinates) (m : Mode) (hne : wavevecReal k m ≠ 0) :
    Module.finrank ℂ (transAmp k m) = 2 := by
  let f : Amplitude →ₗ[ℂ] ℂ := ∑ i : Fin 3, wavevector k m i • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i
  have hne_idx : ∃ i : Fin 3, wavevecReal k m i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  rcases hne_idx with ⟨i₀, hi₀⟩
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    refine ⟨Pi.single i₀ (z / wavevector k m i₀), ?_⟩
    simp only [f, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · have hw : wavevector k m i₀ ≠ 0 := by
        rw [wavevector_eq_ofReal]; exact Complex.ofReal_ne_zero.mpr hi₀
      rw [Pi.single_eq_same]
      exact mul_div_cancel₀ z hw
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  change Module.finrank ℂ (LinearMap.ker f) = 2
  omega

lemma finrank_transAmp_zero (k : Coordinates) (m : Mode) (hz : wavevecReal k m = 0) :
    Module.finrank ℂ (transAmp k m) = 3 := by
  have htop : transAmp k m = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    change (∑ i : Fin 3, wavevector k m i * a i) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [wavevector_eq_ofReal, hz]; simp
  rw [htop, finrank_top, Module.finrank_fin_fun]

def supportedOn (k : Coordinates) (M : Finset Mode) : Submodule ℂ FourierField where
  carrier := {h | h ∈ transverse k ∧ ∀ m ∉ M, h m = 0}
  add_mem' := fun {a b} ha hb => ⟨(transverse k).add_mem ha.1 hb.1, fun m hm => by simp [ha.2 m hm, hb.2 m hm]⟩
  zero_mem' := ⟨(transverse k).zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c {a} ha => ⟨(transverse k).smul_mem c ha.1, fun m hm => by simp [ha.2 m hm]⟩

def supportedOnEquiv (k : Coordinates) (M : Finset Mode) :
    supportedOn k M ≃ₗ[ℂ] (∀ m : M, transAmp k m.1) where
  toFun h m := ⟨h.1 m.1, by
    have hdiv := (mem_transverse_iff k h.1).mp h.2.1 m.1
    simpa [transAmp, LinearMap.mem_ker, Finset.sum_apply] using hdiv⟩
  invFun f := ⟨∑ m : M, Finsupp.single m.1 (f m).1, by
    refine ⟨(mem_transverse_iff k _).mpr fun n => ?_, fun n hn => ?_⟩
    · by_cases hnm : n ∈ M
      · have hval : (∑ m : M, Finsupp.single m.1 (f m).1) n = (f ⟨n, hnm⟩).1 := by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨n, hnm⟩]
          · simp
          · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hval]
        have hf := (f ⟨n, hnm⟩).2
        simpa [transAmp, LinearMap.mem_ker, Finset.sum_apply] using hf
      · have hval : (∑ m : M, Finsupp.single m.1 (f m).1) n = 0 := by
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hnm (h ▸ b.2))
        rw [hval]; simp
    · rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hn (h ▸ b.2))⟩
  map_add' a b := by ext m i; simp
  map_smul' c a := by ext m i; simp
  left_inv h := by
    ext n i
    change (∑ m : M, Finsupp.single m.1 (h.1 m.1)) n i = h.1 n i
    rw [Finsupp.finsetSum_apply]
    by_cases hn : n ∈ M
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [h.2.2 n hn]
      have h0 : (∑ m : M, (Finsupp.single m.1 (h.1 m.1)) n) = 0 :=
        Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hn (h ▸ b.2))
      rw [h0]
  right_inv f := by
    ext m i
    change (∑ b : M, Finsupp.single b.1 (f b).1) m.1 i = (f m).1 i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp
    · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ _) h

instance finite_supportedOn (k : Coordinates) (M : Finset Mode) :
    Module.Finite ℂ (supportedOn k M) :=
  Module.Finite.equiv (supportedOnEquiv k M).symm

lemma finrank_supportedOn (k : Coordinates) (M : Finset Mode) :
    Module.finrank ℂ (supportedOn k M) = ∑ m ∈ M, Module.finrank ℂ (transAmp k m) := by
  rw [(supportedOnEquiv k M).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort M (fun m => Module.finrank ℂ (transAmp k m))

lemma finrank_supportedOn_ne_zero {k : Coordinates} (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) :
    Module.finrank ℂ (supportedOn k M) = 2 * M.card := by
  rw [finrank_supportedOn]
  have h2 : ∀ m ∈ M, Module.finrank ℂ (transAmp k m) = 2 := fun m _ =>
    finrank_transAmp_ne_zero k m (by rw [ne_eq, wavevecReal_eq_zero_iff hk]; tauto)
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

lemma finrank_supportedOn_zero (M : Finset Mode) (h0M : (0 : Mode) ∈ M) :
    Module.finrank ℂ (supportedOn 0 M) = 2 * M.card + 1 := by
  rw [finrank_supportedOn, ← Finset.add_sum_erase _ _ h0M]
  have h0_in : (0 : Coordinates) ∈ reciprocalCell := by
    constructor <;> intro i <;> norm_num
  have h3 : Module.finrank ℂ (transAmp 0 0) = 3 :=
    finrank_transAmp_zero 0 0 ((wavevecReal_eq_zero_iff h0_in 0).mpr ⟨rfl, rfl⟩)
  have h2 : ∀ m ∈ M.erase 0, Module.finrank ℂ (transAmp 0 m) = 2 := fun m hm =>
    finrank_transAmp_ne_zero 0 m (by
      rw [ne_eq, wavevecReal_eq_zero_iff h0_in]
      rintro ⟨_, hm0⟩; exact (Finset.mem_erase.mp hm).1 hm0)
  rw [h3, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0M]
  have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨0, h0M⟩
  omega

lemma exists_subspace_finrank_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (V : Submodule ℂ E) [Module.Finite ℂ V] {j : ℕ} (hj : j ≤ Module.finrank ℂ V) :
    ∃ S : Submodule ℂ E, S ≤ V ∧ Module.Finite ℂ S ∧ Module.finrank ℂ S = j := by
  have : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  let b := Module.finBasis ℂ V
  let J : Finset (Fin (Module.finrank ℂ V)) :=
    Finset.univ.filter fun i => i.val < j
  have hJcard : J.card = j := by
    have hbij : J.card = (Finset.range j).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        have hn' : n < j := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_of_lt_of_le hn' hj⟩, by simp [J, hn'], rfl⟩
    rw [hbij, Finset.card_range]
  let S : Submodule ℂ E := Submodule.span ℂ ((fun i : Fin (Module.finrank ℂ V) => (b i : E)) '' (J : Set _))
  have hSV : S ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, _, rfl⟩
    exact (b i).2
  have hind : LinearIndependent ℂ (fun i : J => (b i.1 : E)) := by
    have hb := b.linearIndependent.comp (fun i : J => i.1) Subtype.val_injective
    exact hb.map' V.subtype (Submodule.ker_subtype V)
  have hsp : Submodule.span ℂ (Set.range fun i : J => (b i.1 : E)) = S := by
    congr 1; ext x; simp
  have hSfin : Module.Finite ℂ S := by
    rw [← hsp]; exact Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hSdim : Module.finrank ℂ S = j := by
    rw [← hsp, finrank_span_eq_card hind, Fintype.card_coe, hJcard]
  exact ⟨S, hSV, hSfin, hSdim⟩

lemma minMax_set_nonempty (ε : Coordinates → ℝ) (k : Coordinates) (j : ℕ) :
    {a | ∃ S : Submodule ℂ FourierField,
      S ≤ transverse k ∧ Module.Finite ℂ S ∧ Module.finrank ℂ S = j ∧
        a = sSup (rayleigh ε k '' {h | h ∈ S ∧ h ≠ 0})}.Nonempty := by
  let M : Finset Mode := (Finset.range j).image fun (n : ℕ) =>
    fun i : Fin 3 => match i with | ⟨0, _⟩ => (n : ℤ) | _ => 0
  have hMcard : M.card = j := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have : (a : ℤ) = (b : ℤ) := congrFun h 0
      omega), Finset.card_range]
  have hge : j ≤ Module.finrank ℂ (supportedOn k M) := by
    rw [finrank_supportedOn]
    calc j = M.card := hMcard.symm
      _ = ∑ _m ∈ M, 1 := by simp
      _ ≤ ∑ m ∈ M, Module.finrank ℂ (transAmp k m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hz : wavevecReal k m = 0
          · rw [finrank_transAmp_zero k m hz]; omega
          · rw [finrank_transAmp_ne_zero k m hz]; omega
  obtain ⟨S, hSV, hSfin, hSdim⟩ := exists_subspace_finrank_eq (supportedOn k M) hge
  refine ⟨sSup (rayleigh ε k '' {h | h ∈ S ∧ h ≠ 0}), S,
    hSV.trans (fun h hh => hh.1), hSfin, hSdim, rfl⟩

lemma minMax_set_bddBelow {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates) (j : ℕ) (hj : 1 ≤ j) :
    BddBelow {a | ∃ S : Submodule ℂ FourierField,
      S ≤ transverse k ∧ Module.Finite ℂ S ∧ Module.finrank ℂ S = j ∧
        a = sSup (rayleigh ε k '' {h | h ∈ S ∧ h ≠ 0})} := by
  refine ⟨0, ?_⟩
  rintro a ⟨S, hS, hSfin, hSdim, rfl⟩
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ S)
  obtain ⟨⟨h, hhS⟩, hhne⟩ := exists_ne (0 : S)
  have hne : h ≠ 0 := fun h0 => hhne (Subtype.ext h0)
  have hbdd := rayleigh_bddAbove_of_finite hε k S hS
  exact (rayleigh_nonneg hε k h).trans (le_csSup hbdd ⟨h, ⟨hhS, hne⟩, rfl⟩)

lemma minMax_nonneg {ε : Coordinates → ℝ} {c : ℝ}
    (hε : PermittivityWithin ε c) (k : Coordinates) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ minMax ε k j := by
  refine le_csInf (minMax_set_nonempty ε k j) ?_
  rintro a ⟨S, hS, hSfin, hSdim, rfl⟩
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ S)
  obtain ⟨⟨h, hhS⟩, hhne⟩ := exists_ne (0 : S)
  have hne : h ≠ 0 := fun h0 => hhne (Subtype.ext h0)
  have hbdd := rayleigh_bddAbove_of_finite hε k S hS
  exact (rayleigh_nonneg hε k h).trans (le_csSup hbdd ⟨h, ⟨hhS, hne⟩, rfl⟩)

lemma permittivityWithin_one : PermittivityWithin (fun _ => 1) 1 :=
  ⟨le_rfl, aemeasurable_const, Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

/-! ## 7. Free-lattice band bounds and `emptyLatticeBound < √(29/25)` -/

lemma bandFrequency_free_136_le {k : Coordinates} (hk : k ∈ reciprocalCell) :
    bandFrequency (fun _ => 1) 136 k ≤ Real.sqrt (219 / 20) := by
  unfold bandFrequency
  refine Real.sqrt_le_sqrt ?_
  set r : ℕ := if k = 0 then 137 else 136
  obtain ⟨g₀, σ, hg0_even, hw⟩ := exists_wedge_reduction (T_mat k)
  set z : Fin 3 → ℝ := actR σ (fun i => T_mat k i - (g₀ i : ℝ))
  have hcnt := upper_wedge_count hw
  let S_pts : Finset (ℕ × ℕ × ℕ) := pts16Nat.toFinset.filter fun p =>
    ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 ≤ 219 / 20
  let toMode : ℕ × ℕ × ℕ → Mode := fun p =>
    T_int_inv (actZ (B3_inv σ) (natTripleToMode p) - g₀)
  have htoMode_even : ∀ p ∈ pts16Nat.toFinset, isEven (actZ (B3_inv σ) (natTripleToMode p) - g₀) := by
    intro p hp
    have hp' := pts16Nat_sound p (List.mem_toFinset.mp hp)
    have hnat_ev : isEven (natTripleToMode p) := by
      change (((p.1 : ℤ) - 4) + ((p.2.1 : ℤ) - 4) + ((p.2.2 : ℤ) - 4)) % 2 = 0
      omega
    have ha := actZ_isEven (B3_inv σ) hnat_ev
    simp only [isEven, Pi.sub_apply] at ha hg0_even ⊢
    omega
  have htoMode_sq : ∀ p ∈ S_pts, waveSq k (toMode p) ≤ 219 / 20 := by
    intro p hp
    have hp_mem : p ∈ pts16Nat.toFinset := (Finset.mem_filter.mp hp).1
    have hp_le : ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 ≤ 219 / 20 :=
      (Finset.mem_filter.mp hp).2
    have hTint : T_int (toMode p) = actZ (B3_inv σ) (natTripleToMode p) - g₀ :=
      T_int_right_inv (htoMode_even p hp_mem)
    have hvec : ∀ i : Fin 3, wavevecReal k (toMode p) i =
        actR (B3_inv σ) (fun j => z j + (natTripleToMode p j : ℝ)) i := by
      intro i
      rw [wavevecReal_eq, hTint, actR_add_actZ, actR_inv_left]
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    calc waveSq k (toMode p)
        = ∑ i : Fin 3, (actR (B3_inv σ) (fun j => z j + (natTripleToMode p j : ℝ)) i) ^ 2 := by
            unfold waveSq; refine Finset.sum_congr rfl fun i _ => by rw [hvec i]
      _ = ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 := actR_sq (B3_inv σ) _
      _ ≤ 219 / 20 := hp_le
  have htoMode_inj : Set.InjOn toMode (pts16Nat.toFinset : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := T_int_right_inv (htoMode_even p₁ hp₁)
    have h2 := T_int_right_inv (htoMode_even p₂ hp₂)
    have hsub : actZ (B3_inv σ) (natTripleToMode p₁) - g₀ =
        actZ (B3_inv σ) (natTripleToMode p₂) - g₀ := by
      rw [← h1, ← h2]
      exact congrArg T_int heq
    have hact : actZ (B3_inv σ) (natTripleToMode p₁) = actZ (B3_inv σ) (natTripleToMode p₂) :=
      sub_left_inj.mp hsub
    have hmode : natTripleToMode p₁ = natTripleToMode p₂ := by
      have := congrArg (actZ σ) hact
      rwa [actZ_inv_right, actZ_inv_right] at this
    exact natTripleToMode_injective hmode
  let M : Finset Mode := S_pts.image toMode
  have hMcard : 68 ≤ M.card := by
    rw [Finset.card_image_of_injOn (htoMode_inj.mono (Finset.filter_subset _ _))]
    exact hcnt
  have hM_sq : ∀ m ∈ M, waveSq k m ≤ 219 / 20 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    exact htoMode_sq p hp
  have hr_le : r ≤ Module.finrank ℂ (supportedOn k M) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [r, ↓reduceIte]
      have h0M : (0 : Mode) ∈ M := by
        have h0z : ∑ i : Fin 3, (z i + ((actZ σ g₀) i : ℝ)) ^ 2 = 0 := by
          have hvec0 : ∀ i : Fin 3, z i + ((actZ σ g₀) i : ℝ) = 0 := by
            intro i
            have hT0 : ∀ j : Fin 3, T_mat 0 j = 0 := fun j => by fin_cases j <;> simp [T_mat]
            have : z i = actR σ (fun j => (0 : ℝ) - (g₀ j : ℝ)) i := by
              simp only [z, hT0]
            rw [this]
            simp only [actR, actZ]
            by_cases hs : σ.2 i = true <;> simp [hs]
          simp [hvec0]
        have h0ev : isEven (actZ σ g₀) := actZ_isEven σ hg0_even
        obtain ⟨p, hp, hpeq⟩ := mem_pts16_of_sq_lt_lower hw (actZ σ g₀) h0ev (by linarith)
        have hpS : p ∈ S_pts := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, by rw [hpeq]; linarith⟩
        refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
        simp only [toMode, hpeq, actZ_inv_left, sub_self]
        ext i; fin_cases i <;> simp [T_int_inv]
      rw [finrank_supportedOn_zero M h0M]
      omega
    · simp only [r, hk0, ↓reduceIte]
      rw [finrank_supportedOn_ne_zero hk hk0 M]
      omega
  obtain ⟨S, hSV, hSfin, hSdim⟩ := exists_subspace_finrank_eq (supportedOn k M) hr_le
  have hS_le : sSup (rayleigh (fun _ => 1) k '' {h | h ∈ S ∧ h ≠ 0}) ≤ 219 / 20 := by
    have hS_pos : 0 < Module.finrank ℂ S := by
      rw [hSdim]; simp only [r]; split_ifs <;> omega
    have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos hS_pos
    obtain ⟨⟨h0, hh0S⟩, hh0ne⟩ := exists_ne (0 : S)
    have hne : (rayleigh (fun _ => 1) k '' {h | h ∈ S ∧ h ≠ 0}).Nonempty :=
      ⟨rayleigh (fun _ => 1) k h0, h0, ⟨hh0S, fun h => hh0ne (Subtype.ext h)⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨h, ⟨hhS, hhne⟩, rfl⟩
    have hhV := hSV hhS
    rw [rayleigh_free_eq k h hhV.1]
    have hnum_le : (h.sum fun m a => waveSq k m * normSquared a) ≤
        (219 / 20 : ℝ) * h.sum (fun _ a => normSquared a) := by
      unfold Finsupp.sum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hmM : m ∈ M := by
        by_contra hnotM
        exact Finsupp.mem_support_iff.mp hm (hhV.2 m hnotM)
      exact mul_le_mul_of_nonneg_right (hM_sq m hmM) (normSquared_nonneg _)
    have hpos := fourierField_normSq_pos hhne
    exact (div_le_iff₀ hpos).mpr hnum_le
  refine (csInf_le (minMax_set_bddBelow permittivityWithin_one k r (by simp only [r]; split_ifs <;> omega))
    ⟨S, hSV.trans (fun h hh => hh.1), hSfin, hSdim, rfl⟩).trans hS_le

lemma bandFrequency_free_137_ge {k : Coordinates} (hk : k ∈ reciprocalCell) :
    Real.sqrt (19 / 2) ≤ bandFrequency (fun _ => 1) 137 k := by
  unfold bandFrequency
  refine Real.sqrt_le_sqrt ?_
  set r : ℕ := if k = 0 then 138 else 137
  obtain ⟨g₀, σ, hg0_even, hw⟩ := exists_wedge_reduction (T_mat k)
  set z : Fin 3 → ℝ := actR σ (fun i => T_mat k i - (g₀ i : ℝ))
  have hcnt := lower_wedge_count hw
  let S_pts : Finset (ℕ × ℕ × ℕ) := pts16Nat.toFinset.filter fun p =>
    ∑ i : Fin 3, (z i + (natTripleToMode p i : ℝ)) ^ 2 < 19 / 2
  let toMode : ℕ × ℕ × ℕ → Mode := fun p =>
    T_int_inv (actZ (B3_inv σ) (natTripleToMode p) - g₀)
  let M : Finset Mode := S_pts.image toMode
  have hMcard : M.card ≤ 68 := Finset.card_image_le.trans hcnt
  have hnotM_ge : ∀ m : Mode, m ∉ M → (19 / 2 : ℝ) ≤ waveSq k m := by
    intro m hm
    by_contra hlt
    push Not at hlt
    let g : Mode := actZ σ (T_int m + g₀)
    have hgev : isEven g := by
      refine actZ_isEven σ ?_
      have ht := T_int_isEven m
      simp only [isEven, Pi.add_apply] at ht hg0_even ⊢
      omega
    have hsq : ∑ i : Fin 3, (z i + (g i : ℝ)) ^ 2 = waveSq k m := by
      have hvec : ∀ i : Fin 3, z i + (g i : ℝ) = actR σ (wavevecReal k m) i := by
        intro i
        have h1 : wavevecReal k m = fun j => (T_mat k j - (g₀ j : ℝ)) + ((T_int m + g₀) j : ℝ) := by
          ext j; rw [wavevecReal_eq]; simp only [Pi.add_apply, Int.cast_add]; ring
        rw [h1, actR_add_actZ]
      calc ∑ i : Fin 3, (z i + (g i : ℝ)) ^ 2
          = ∑ i : Fin 3, (actR σ (wavevecReal k m) i) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [hvec i]
        _ = waveSq k m := actR_sq σ (wavevecReal k m)
    obtain ⟨p, hp, hpeq⟩ := mem_pts16_of_sq_lt_lower hw g hgev (hsq.symm ▸ hlt)
    have hpS : p ∈ S_pts := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, by rw [hpeq, hsq]; exact hlt⟩
    apply hm
    refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
    simp only [toMode, hpeq, g, actZ_inv_left, add_sub_cancel_right, T_int_left_inv]
  have hdim_lt : Module.finrank ℂ (supportedOn k M) < r := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [r, ↓reduceIte]
      have h0M : (0 : Mode) ∈ M := by
        by_contra hnot0
        have hge := hnotM_ge 0 hnot0
        have h0sq : waveSq 0 0 = 0 := by simp [waveSq, wavevecReal, Fin.sum_univ_three]
        linarith
      rw [finrank_supportedOn_zero M h0M]
      omega
    · simp only [r, hk0, ↓reduceIte]
      rw [finrank_supportedOn_ne_zero hk hk0 M]
      omega
  refine le_csInf (minMax_set_nonempty (fun _ => 1) k r) ?_
  rintro a ⟨S, hS, hSfin, hSdim, rfl⟩
  let P : S →ₗ[ℂ] (∀ m : M, transAmp k m.1) :=
    { toFun := fun h m => ⟨h.1 m.1, by
        have hdiv := (mem_transverse_iff k h.1).mp (hS h.2) m.1
        simpa [transAmp, LinearMap.mem_ker, Finset.sum_apply] using hdiv⟩
      map_add' := fun a b => by ext m i; simp
      map_smul' := fun c a => by ext m i; simp }
  have hcod_dim : Module.finrank ℂ (∀ m : M, transAmp k m.1) = Module.finrank ℂ (supportedOn k M) :=
    (supportedOnEquiv k M).symm.finrank_eq
  have hlt_dim : Module.finrank ℂ (∀ m : M, transAmp k m.1) < Module.finrank ℂ S := by
    omega
  have : Module.Finite ℂ S := hSfin
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  obtain ⟨bS⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ S)) ℂ S) := ⟨Module.finBasis ℂ S⟩
  have hnotli : ¬ LinearIndependent ℂ (fun i : Fin (Module.finrank ℂ S) => P (bS i)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotli
  obtain ⟨c, hcsum, i₀, hi₀⟩ := hnotli
  let xS : S := bS.equivFun.symm c
  have hneS : xS ≠ 0 := by
    intro hx0
    apply hi₀
    have h1 : bS.equivFun xS = 0 := by rw [hx0, map_zero]
    rw [show bS.equivFun xS = c from bS.equivFun.apply_symm_apply c] at h1
    exact congrFun h1 i₀
  have hP0 : P xS = 0 := by
    have hx_sum : xS = ∑ i, c i • bS i := by simp [xS]
    rw [hx_sum, map_sum]
    simpa [map_smul] using hcsum
  let h : FourierField := xS.1
  have hhS : h ∈ S := xS.2
  have hne0 : h ≠ 0 := fun h0 => hneS (Subtype.ext h0)
  have hzero_M : ∀ m ∈ M, h m = 0 := fun m hm => by
    have := congrArg (fun f : ∀ b : M, transAmp k b.1 => (f ⟨m, hm⟩).1) hP0
    simpa [P, h] using this
  have hray_ge : (19 / 2 : ℝ) ≤ rayleigh (fun _ => 1) k h := by
    rw [rayleigh_free_eq k h (hS hhS)]
    have hpos := fourierField_normSq_pos hne0
    rw [le_div_iff₀ hpos]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hnotM : m ∉ M := fun hmem => Finsupp.mem_support_iff.mp hm (hzero_M m hmem)
    exact mul_le_mul_of_nonneg_right (hnotM_ge m hnotM) (normSquared_nonneg _)
  have hbdd := rayleigh_bddAbove_of_finite permittivityWithin_one k S hS
  exact hray_ge.trans (le_csSup hbdd ⟨h, ⟨hhS, hne0⟩, rfl⟩)

theorem emptyLatticeBound_lt_target : emptyLatticeBound < Real.sqrt (29 / 25) := by
  have h0_mem : (0 : Coordinates) ∈ reciprocalCell := by
    constructor <;> intro i <;> norm_num
  have hne_rc : reciprocalCell.Nonempty := ⟨0, h0_mem⟩
  have hsup_le : sSup (bandFrequency (fun _ => 1) 136 '' reciprocalCell) ≤ Real.sqrt (219 / 20) := by
    refine csSup_le (hne_rc.image _) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact bandFrequency_free_136_le hk
  have hinf_ge : Real.sqrt (19 / 2) ≤ sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell) := by
    refine le_csInf (hne_rc.image _) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact bandFrequency_free_137_ge hk
  have hinf_pos : 0 < Real.sqrt (19 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : sSup (bandFrequency (fun _ => 1) 136 '' reciprocalCell) /
      sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell) ≤
      Real.sqrt (219 / 20) / Real.sqrt (19 / 2) := by
    calc sSup (bandFrequency (fun _ => 1) 136 '' reciprocalCell) /
          sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell)
        ≤ Real.sqrt (219 / 20) / sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell) :=
          div_le_div_of_nonneg_right hsup_le (le_of_lt (lt_of_lt_of_le hinf_pos hinf_ge))
      _ ≤ Real.sqrt (219 / 20) / Real.sqrt (19 / 2) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hinf_pos hinf_ge
  unfold emptyLatticeBound
  have hle : (2003 / 1997 : ℝ) *
      (sSup (bandFrequency (fun _ => 1) 136 '' reciprocalCell) /
        sInf (bandFrequency (fun _ => 1) 137 '' reciprocalCell)) ≤
      (2003 / 1997 : ℝ) * (Real.sqrt (219 / 20) / Real.sqrt (19 / 2)) :=
    mul_le_mul_of_nonneg_left hdiv (by norm_num)
  refine lt_of_le_of_lt hle ?_
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 219 / 20)]
  have hrew : (2003 / 1997 : ℝ) = Real.sqrt ((2003 / 1997 : ℝ) ^ 2) := by
    rw [Real.sqrt_sq (by norm_num)]
  rw [hrew, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end

end PC001936.EmptyLattice

namespace PC001936.Spectral

open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## 1. Diagonal operators and spectral quadratic form helper -/

def diagOp {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 fun i => (α i : ℂ) * x.ofLp i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

lemma diagOp_apply {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    (diagOp α x).ofLp i = (α i : ℂ) * x.ofLp i := rfl

lemma diagOp_isSymmetric {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    (diagOp α).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma diagOp_norm_sq {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ‖diagOp α x‖ ^ 2 = ∑ i : ι, (α i) ^ 2 * ‖x.ofLp i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma inner_diagOp_re {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    (⟪x, diagOp α x⟫_ℂ).re = ∑ i : ι, α i * ‖x.ofLp i‖ ^ 2 := by
  simp only [PiLp.inner_apply, diagOp_apply, RCLike.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (α i : ℂ) * x.ofLp i * starRingEnd ℂ (x.ofLp i) =
      ((α i * Complex.normSq (x.ofLp i) : ℝ) : ℂ) := by
    rw [mul_assoc, mul_comm (x.ofLp i), ← Complex.normSq_eq_conj_mul_self]
    push_cast; rfl
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma diagOp_injective {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) :
    Function.Injective (diagOp α) := by
  intro x y hxy
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℂ ι => z.ofLp i) hxy
  simp only [diagOp_apply] at hi
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hα i)) hi

lemma finrank_map_of_injective {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (L : E →ₗ[ℂ] F) (S : Submodule ℂ E)
    [Module.Finite ℂ S] (hinj : Function.Injective (L.domRestrict S)) :
    Module.finrank ℂ (S.map L) = Module.finrank ℂ S := by
  have hker : LinearMap.ker (L.domRestrict S) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range (L.domRestrict S) = S.map L := by
    ext y
    simp [Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker (L.domRestrict S)
  rw [hker, hrange, finrank_bot, add_zero] at hrn
  exact hrn

lemma symmetric_quadratic_form_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {W : E →ₗ[ℂ] E} (hW : W.IsSymmetric) {n : ℕ}
    (hdim : Module.finrank ℂ E = n) (x : E) :
    (⟪x, W x⟫_ℂ).re =
      ∑ i : Fin n, hW.eigenvalues hdim i * ‖((hW.eigenvectorBasis hdim).repr x).ofLp i‖ ^ 2 := by
  set b := hW.eigenvectorBasis hdim
  set μ := hW.eigenvalues hdim
  have hx : x = ∑ i : Fin n, (b.repr x).ofLp i • b i := by
    have h := (b.sum_repr' x).symm
    convert h using 2 with i
    rw [b.repr_apply_apply]
  have hWx : W x = ∑ i : Fin n, ((μ i : ℂ) * (b.repr x).ofLp i) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have heig : W (b i) = (μ i : ℂ) • b i := hW.apply_eigenvectorBasis hdim i
    rw [heig, smul_smul, mul_comm]
  have hinner : ⟪x, W x⟫_ℂ =
      ∑ i : Fin n, (μ i : ℂ) * ((b.repr x).ofLp i * starRingEnd ℂ ((b.repr x).ofLp i)) := by
    calc ⟪x, W x⟫_ℂ
        = ⟪∑ i : Fin n, (b.repr x).ofLp i • b i,
            ∑ j : Fin n, ((μ j : ℂ) * (b.repr x).ofLp j) • b j⟫_ℂ := by
          rw [← hx, ← hWx]
      _ = _ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          have hterm : ∀ j : Fin n,
              ⟪(b.repr x).ofLp i • b i, ((μ j : ℂ) * (b.repr x).ofLp j) • b j⟫_ℂ =
                if i = j then (μ i : ℂ) * ((b.repr x).ofLp i * starRingEnd ℂ ((b.repr x).ofLp i)) else 0 := by
            intro j
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
            split_ifs with hij
            · subst hij; simp only [mul_one]; ring
            · simp
          rw [Finset.sum_congr rfl fun j _ => hterm j]
          simp
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (μ i : ℂ) * ((b.repr x).ofLp i * starRingEnd ℂ ((b.repr x).ofLp i)) =
      ((μ i * Complex.normSq ((b.repr x).ofLp i) : ℝ) : ℂ) := by
    rw [mul_comm ((b.repr x).ofLp i), ← Complex.normSq_eq_conj_mul_self]
    push_cast; rfl
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## 2. Adjoint-image norm inequality -/

lemma adjoint_ge_of_ge {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (L : E →ₗ[ℂ] F) (S : Submodule ℂ E)
    (hge : ∀ u ∈ S, ‖u‖ ≤ ‖L u‖) :
    Module.finrank ℂ (S.map L) = Module.finrank ℂ S ∧
      ∀ v ∈ S.map L, ‖v‖ ≤ ‖LinearMap.adjoint L v‖ := by
  have hinj : Function.Injective (L.domRestrict S) := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    ext
    have hdiff : u₁ - u₂ ∈ S := S.sub_mem hu₁ hu₂
    have hzero : L (u₁ - u₂) = 0 := by
      have : L u₁ = L u₂ := heq
      rw [map_sub, this, sub_self]
    have hle := hge (u₁ - u₂) hdiff
    rw [hzero, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  refine ⟨finrank_map_of_injective L S hinj, ?_⟩
  intro v hv
  rcases Submodule.mem_map.mp hv with ⟨u, huS, rfl⟩
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hlu_ge : ‖u‖ ≤ ‖L u‖ := hge u huS
    have hlu_pos : 0 < ‖L u‖ := lt_of_lt_of_le hu_pos hlu_ge
    have hcs : ‖⟪LinearMap.adjoint L (L u), u⟫_ℂ‖ ≤ ‖LinearMap.adjoint L (L u)‖ * ‖u‖ :=
      norm_inner_le_norm (LinearMap.adjoint L (L u)) u
    rw [LinearMap.adjoint_inner_left] at hcs
    have hself : ⟪L u, L u⟫_ℂ = ((‖L u‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hself, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hcs
    have hstep : ‖L u‖ ^ 2 ≤ ‖LinearMap.adjoint L (L u)‖ * ‖L u‖ :=
      hcs.trans (mul_le_mul_of_nonneg_left hlu_ge (norm_nonneg _))
    nlinarith

/-! ## 3. Hermitian square root of `0 ≤ W ≤ I` -/

lemma exists_hermitian_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {W : E →ₗ[ℂ] E} (hW : W.IsSymmetric)
    (hW0 : ∀ x : E, 0 ≤ (⟪x, W x⟫_ℂ).re)
    (hW1 : ∀ x : E, (⟪x, W x⟫_ℂ).re ≤ ‖x‖ ^ 2) :
    ∃ R : E →ₗ[ℂ] E, R.IsSymmetric ∧
      (∀ x : E, ‖R x‖ ^ 2 = (⟪x, W x⟫_ℂ).re) ∧
      (∀ x : E, ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2) := by
  set n := Module.finrank ℂ E
  set b := hW.eigenvectorBasis (rfl : Module.finrank ℂ E = n)
  set μ := hW.eigenvalues (rfl : Module.finrank ℂ E = n)
  have hbi_inner : ∀ i : Fin n, (⟪b i, W (b i)⟫_ℂ).re = μ i := by
    intro i
    rw [hW.apply_eigenvectorBasis rfl i, inner_smul_right]
    have h1 : ⟪b i, b i⟫_ℂ = 1 := by simp
    rw [h1, mul_one]
    exact Complex.ofReal_re (μ i)
  have hμ0 : ∀ i : Fin n, 0 ≤ μ i := fun i => by rw [← hbi_inner i]; exact hW0 (b i)
  have hμ1 : ∀ i : Fin n, μ i ≤ 1 := fun i => by
    have h := hW1 (b i)
    rw [hbi_inner i, b.orthonormal.1 i, one_pow] at h
    exact h
  let D : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    diagOp (fun i => Real.sqrt (μ i))
  let R : E →ₗ[ℂ] E := b.repr.symm.toLinearMap.comp (D.comp b.repr.toLinearMap)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x y
    change ⟪b.repr.symm (D (b.repr x)), y⟫_ℂ = ⟪x, b.repr.symm (D (b.repr y))⟫_ℂ
    rw [← b.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rw [← b.repr.inner_map_map x, LinearIsometryEquiv.apply_symm_apply]
    exact diagOp_isSymmetric (fun i => Real.sqrt (μ i)) (b.repr x) (b.repr y)
  · intro x
    change ‖b.repr.symm (D (b.repr x))‖ ^ 2 = (⟪x, W x⟫_ℂ).re
    rw [b.repr.symm.norm_map, diagOp_norm_sq, symmetric_quadratic_form_eq hW rfl x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (hμ0 i)]
  · intro x
    change ‖b.repr.symm (D (b.repr x))‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [b.repr.symm.norm_map, diagOp_norm_sq, ← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.sq_sqrt (hμ0 i)]
    exact mul_le_of_le_one_left (sq_nonneg _) (hμ1 i)

/-! ## 4. Finite-dimensional Resolvent Cutoff Lemma (Lemma 1) -/

def embedFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι) :
    EuclideanSpace ℂ {i // i ∈ F} →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun y := WithLp.toLp 2 fun i => if hi : i ∈ F then y.ofLp ⟨i, hi⟩ else 0
  map_add' y₁ y₂ := by
    ext i; by_cases hi : i ∈ F <;> simp [hi]
  map_smul' c y := by
    ext i; by_cases hi : i ∈ F <;> simp [hi]

lemma embedFinset_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι)
    (y : EuclideanSpace ℂ {i // i ∈ F}) (i : ι) :
    (embedFinset F y).ofLp i = if hi : i ∈ F then y.ofLp ⟨i, hi⟩ else 0 := rfl

lemma resolvent_cutoff_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (W : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (hW : W.IsSymmetric)
    (hW0 : ∀ x, 0 ≤ (⟪x, W x⟫_ℂ).re)
    (hW1 : ∀ x, (⟪x, W x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    (z g0 s : ℝ) (hz : 0 < z) (hg0 : 0 < g0) (hs : (1 + g0) * z < s)
    (hd : ∀ i, z < d i)
    (F : Finset ι) (hF_lt : ∀ i ∈ F, d i < s) (hF_ge : ∀ i ∉ F, s ≤ d i)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (r : ℕ) (hr : r ≤ Module.finrank ℂ S)
    (hS : ∀ x ∈ S, ∑ i : ι, d i * ‖x.ofLp i‖ ^ 2 ≤
      z * (‖x‖ ^ 2 + g0 * (⟪x, W x⟫_ℂ).re)) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ {i // i ∈ F}),
      r ≤ Module.finrank ℂ U ∧
      ∀ y ∈ U,
        ∑ i : {i // i ∈ F},
          ((s - (1 + g0) * z) * (d i.1 - z) / (g0 * z * (s - d i.1))) * ‖y.ofLp i‖ ^ 2 ≤
          (⟪embedFinset F y, W (embedFinset F y)⟫_ℂ).re := by
  obtain ⟨R, hR_sym, hR_eq, hR_le⟩ := exists_hermitian_sqrt hW hW0 hW1
  have hsz : 0 < s - z := by nlinarith
  have hsgz : 0 < s - (1 + g0) * z := by linarith
  -- Step 1: Change variables Δ = (D - z I)^{1/2}
  let α : ι → ℝ := fun i => Real.sqrt (d i - z)
  have hα_pos : ∀ i, 0 < α i := fun i => Real.sqrt_pos.mpr (sub_pos.mpr (hd i))
  let Δ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := diagOp α
  let Δinv : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := diagOp (fun i => (α i)⁻¹)
  have hΔ_inv : ∀ x, Δinv (Δ x) = x := by
    intro x; ext i
    simp only [Δ, Δinv, diagOp_apply, ← mul_assoc]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hα_pos i))]
    simp
  let S' := S.map Δ
  have hS'_dim : Module.finrank ℂ S' = Module.finrank ℂ S :=
    finrank_map_of_injective Δ S (fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
      Subtype.ext (diagOp_injective (fun i => ne_of_gt (hα_pos i)) h))
  -- Step 2: B = √(z g0) R Δ⁻¹ satisfies ‖u‖ ≤ ‖B u‖ on S'
  let cB : ℝ := Real.sqrt (z * g0)
  have hcB_sq : cB ^ 2 = z * g0 := Real.sq_sqrt (le_of_lt (mul_pos hz hg0))
  let B : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := (cB : ℂ) • (R.comp Δinv)
  have hB_ge : ∀ u ∈ S', ‖u‖ ≤ ‖B u‖ := by
    intro u hu
    rcases Submodule.mem_map.mp hu with ⟨x, hxS, rfl⟩
    have hBu : B (Δ x) = (cB : ℂ) • R x := by
      simp [B, hΔ_inv]
    have hnorm_sq : ‖Δ x‖ ^ 2 ≤ ‖B (Δ x)‖ ^ 2 := by
      rw [hBu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        hcB_sq, hR_eq, diagOp_norm_sq]
      have h1 : ∑ i : ι, α i ^ 2 * ‖x.ofLp i‖ ^ 2 =
          (∑ i : ι, d i * ‖x.ofLp i‖ ^ 2) - z * ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.sq_sqrt (le_of_lt (sub_pos.mpr (hd i)))]
        ring
      rw [h1]
      linarith [hS x hxS]
    nlinarith [norm_nonneg (Δ x), norm_nonneg (B (Δ x))]
  obtain ⟨hV_dim, hBadj_ge⟩ := adjoint_ge_of_ge B S' hB_ge
  let V := S'.map B
  have hBadj_eq : ∀ v, LinearMap.adjoint B v = (cB : ℂ) • Δinv (R v) := by
    intro v
    apply ext_inner_right ℂ
    intro u
    rw [LinearMap.adjoint_inner_left]
    symm
    change ⟪(cB : ℂ) • Δinv (R v), u⟫_ℂ = ⟪v, (cB : ℂ) • R (Δinv u)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      diagOp_isSymmetric (fun i => (α i)⁻¹) (R v) u, hR_sym v (Δinv u)]
  -- Step 3: Resolvent split on V
  let H : {i // i ∈ F} → ℝ := fun i => (d i.1 - z)⁻¹ - (s - z)⁻¹
  have hH_pos : ∀ i : {i // i ∈ F}, 0 < H i := by
    intro i
    have hdi := hd i.1
    have hds := hF_lt i.1 i.2
    have : (s - z)⁻¹ < (d i.1 - z)⁻¹ :=
      inv_strictAnti₀ (sub_pos.mpr hdi) (sub_lt_sub_right hds z)
    linarith
  have hH_eq : ∀ i : {i // i ∈ F}, H i = (s - d i.1) / ((d i.1 - z) * (s - z)) := by
    intro i
    have h1 : d i.1 - z ≠ 0 := ne_of_gt (sub_pos.mpr (hd i.1))
    have h2 : s - z ≠ 0 := ne_of_gt hsz
    simp only [H]; field_simp; ring
  let c0 : ℝ := (s - (1 + g0) * z) / (z * g0 * (s - z))
  have hc0_pos : 0 < c0 := by positivity
  let γ : {i // i ∈ F} → ℝ := fun i => Real.sqrt (H i / c0)
  have hγ_pos : ∀ i : {i // i ∈ F}, 0 < γ i := fun i => Real.sqrt_pos.mpr (div_pos (hH_pos i) hc0_pos)
  let A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ {i // i ∈ F} :=
    { toFun := fun v => WithLp.toLp 2 fun i => (γ i : ℂ) * (R v).ofLp i.1
      map_add' := fun v₁ v₂ => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp [mul_left_comm] }
  have hA_ge : ∀ v ∈ V, ‖v‖ ≤ ‖A v‖ := by
    intro v hv
    have h1 : ‖v‖ ^ 2 ≤ ‖LinearMap.adjoint B v‖ ^ 2 := by
      have := hBadj_ge v hv
      nlinarith [norm_nonneg v, norm_nonneg (LinearMap.adjoint B v)]
    have hBadj_sq : ‖LinearMap.adjoint B v‖ ^ 2 =
        z * g0 * ∑ i : ι, (d i - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2 := by
      rw [hBadj_eq v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, hcB_sq, diagOp_norm_sq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inv_pow, Real.sq_sqrt (le_of_lt (sub_pos.mpr (hd i)))]
    have hsplit :
        ∑ i : ι, (d i - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2 ≤
          (s - z)⁻¹ * ‖R v‖ ^ 2 + ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      have hF_sum : ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 =
          ∑ i ∈ F, ((d i - z)⁻¹ - (s - z)⁻¹) * ‖(R v).ofLp i‖ ^ 2 :=
        (Finset.sum_coe_sort F (fun i => ((d i - z)⁻¹ - (s - z)⁻¹) * ‖(R v).ofLp i‖ ^ 2))
      rw [hF_sum]
      have hsplit_univ : ∀ f : ι → ℝ, ∑ i : ι, f i = (∑ i ∈ F, f i) + ∑ i ∈ Fᶜ, f i :=
        fun f => (Finset.sum_add_sum_compl F f).symm
      rw [hsplit_univ (fun i => (d i - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2),
          hsplit_univ (fun i => (s - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2)]
      have hF_eq : (∑ i ∈ F, (d i - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2) =
          (∑ i ∈ F, (s - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2) +
            ∑ i ∈ F, ((d i - z)⁻¹ - (s - z)⁻¹) * ‖(R v).ofLp i‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hcompl_le : ∑ i ∈ Fᶜ, (d i - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2 ≤
          ∑ i ∈ Fᶜ, (s - z)⁻¹ * ‖(R v).ofLp i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnotF : i ∉ F := Finset.mem_compl.mp hi
        have hge := hF_ge i hnotF
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact inv_anti₀ hsz (sub_le_sub_right hge z)
      linarith
    have hnormA_sq : ‖A v‖ ^ 2 = (c0)⁻¹ * ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(γ i : ℂ) * (R v).ofLp i.1‖ ^ 2 = c0⁻¹ * (H i * ‖(R v).ofLp i.1‖ ^ 2)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (le_of_lt (div_pos (hH_pos i) hc0_pos))]
      ring
    have hcomb : ‖v‖ ^ 2 ≤ z * g0 * (s - z)⁻¹ * ‖v‖ ^ 2 +
        z * g0 * ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 := by
      have hzg_nn : 0 ≤ z * g0 := le_of_lt (mul_pos hz hg0)
      have hR_bound : (s - z)⁻¹ * ‖R v‖ ^ 2 ≤ (s - z)⁻¹ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hR_le v) (inv_nonneg.mpr (le_of_lt hsz))
      have h2 := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hR_bound le_rfl)) hzg_nn
      linarith
    have hcoef : (1 - z * g0 * (s - z)⁻¹) = z * g0 * c0 := by
      simp only [c0]
      have h1 : z ≠ 0 := ne_of_gt hz
      have h2 : g0 ≠ 0 := ne_of_gt hg0
      have h3 : s - z ≠ 0 := ne_of_gt hsz
      field_simp; ring
    have hfinal : ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
      rw [hnormA_sq]
      have hsub : z * g0 * c0 * ‖v‖ ^ 2 ≤ z * g0 * ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 := by
        nlinarith [hcomb, hcoef]
      have hzg : 0 < z * g0 := mul_pos hz hg0
      have hdiv : c0 * ‖v‖ ^ 2 ≤ ∑ i : {i // i ∈ F}, H i * ‖(R v).ofLp i.1‖ ^ 2 := by
        nlinarith
      have hc0_inv : 0 < c0⁻¹ := inv_pos.mpr hc0_pos
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hc0_inv)
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc0_pos), one_mul] at hmul
    nlinarith [norm_nonneg v, norm_nonneg (A v)]
  -- Step 4: Second adjoint-image lemma on A
  obtain ⟨hU'_dim, hAadj_ge⟩ := adjoint_ge_of_ge A V hA_ge
  let U' := V.map A
  have hAadj_eq : ∀ w : EuclideanSpace ℂ {i // i ∈ F},
      LinearMap.adjoint A w = R (embedFinset F (diagOp γ w)) := by
    intro w
    apply ext_inner_right ℂ
    intro v
    rw [LinearMap.adjoint_inner_left, hR_sym]
    symm
    simp only [PiLp.inner_apply, embedFinset_apply, diagOp_apply, RCLike.inner_apply]
    change ∑ i : ι, (R v).ofLp i * starRingEnd ℂ (if hi : i ∈ F then (γ ⟨i, hi⟩ : ℂ) * w.ofLp ⟨i, hi⟩ else 0) =
      ∑ i : {i // i ∈ F}, ((γ i : ℂ) * (R v).ofLp i.1) * starRingEnd ℂ (w.ofLp i)
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => by simp [hi])]
    rw [← Finset.sum_coe_sort F (fun i =>
      (R v).ofLp i * starRingEnd ℂ (if hi : i ∈ F then (γ ⟨i, hi⟩ : ℂ) * w.ofLp ⟨i, hi⟩ else 0))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.2, ↓reduceDIte, map_mul, Complex.conj_ofReal]
    ring
  -- Step 5: Change variables Φ = diagOp γ on E_F
  let Φ : EuclideanSpace ℂ {i // i ∈ F} →ₗ[ℂ] EuclideanSpace ℂ {i // i ∈ F} := diagOp γ
  let U := U'.map Φ
  have hU_dim : Module.finrank ℂ U = Module.finrank ℂ U' :=
    finrank_map_of_injective Φ U' (fun ⟨w₁, _⟩ ⟨w₂, _⟩ h =>
      Subtype.ext (diagOp_injective (fun i => ne_of_gt (hγ_pos i)) h))
  refine ⟨U, ?_, ?_⟩
  · dsimp only [U, U', V, S'] at *
    omega
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨w, hwU', rfl⟩
    have hnorm_w : ‖w‖ ^ 2 ≤ ‖R (embedFinset F (Φ w))‖ ^ 2 := by
      have := hAadj_ge w hwU'
      rw [hAadj_eq w] at this
      nlinarith [norm_nonneg w, norm_nonneg (R (embedFinset F (Φ w)))]
    rw [hR_eq] at hnorm_w
    refine le_trans ?_ hnorm_w
    rw [PiLp.norm_sq_eq_of_L2]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    change ((s - (1 + g0) * z) * (d i.1 - z) / (g0 * z * (s - d i.1))) *
        ‖(γ i : ℂ) * w.ofLp i‖ ^ 2 = ‖w.ofLp i‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (le_of_lt (div_pos (hH_pos i) hc0_pos)), ← mul_assoc]
    have hG_cancel : ((s - (1 + g0) * z) * (d i.1 - z) / (g0 * z * (s - d i.1))) * (H i / c0) = 1 := by
      rw [hH_eq i]
      simp only [c0]
      have h1 : g0 ≠ 0 := ne_of_gt hg0
      have h2 : z ≠ 0 := ne_of_gt hz
      have h3 : s - d i.1 ≠ 0 := ne_of_gt (sub_pos.mpr (hF_lt i.1 i.2))
      have h4 : d i.1 - z ≠ 0 := ne_of_gt (sub_pos.mpr (hd i.1))
      have h5 : s - z ≠ 0 := ne_of_gt hsz
      have h6 : s - (1 + g0) * z ≠ 0 := ne_of_gt hsgz
      field_simp
    rw [hG_cancel, one_mul]

/-! ## 5. Hilbert-Schmidt lower bound -/

lemma hilbert_schmidt_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (hM : M.IsSymmetric)
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (r : ℕ) (hr : r ≤ Module.finrank ℂ U)
    (hU : ∀ y ∈ U, 0 ≤ (⟪y, M y⟫_ℂ).re) :
    let Sβ := diagOp (fun i => Real.sqrt (β i))
    let T := LinearMap.id + Sβ.comp (M.comp Sβ)
    let e := EuclideanSpace.basisFun ι ℂ
    (r : ℝ) ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (⟪e i, T (e j)⟫_ℂ) := by
  intro Sβ T e
  have hSβ_sym : Sβ.IsSymmetric := diagOp_isSymmetric _
  have hT_sym : T.IsSymmetric := by
    intro x y
    change ⟪x + Sβ (M (Sβ x)), y⟫_ℂ = ⟪x, y + Sβ (M (Sβ y))⟫_ℂ
    rw [inner_add_left, inner_add_right, hSβ_sym (M (Sβ x)) y, hM (Sβ x) (Sβ y),
      ← hSβ_sym x (M (Sβ y))]
  set n := Module.finrank ℂ (EuclideanSpace ℂ ι)
  set b := hT_sym.eigenvectorBasis (rfl : Module.finrank ℂ (EuclideanSpace ℂ ι) = n)
  set μ := hT_sym.eigenvalues (rfl : Module.finrank ℂ (EuclideanSpace ℂ ι) = n)
  have hHS_eq : ∑ i : ι, ∑ j : ι, Complex.normSq (⟪e i, T (e j)⟫_ℂ) = ∑ k : Fin n, (μ k) ^ 2 := by
    have h1 : ∀ j : ι, ∑ i : ι, Complex.normSq (⟪e i, T (e j)⟫_ℂ) = ‖T (e j)‖ ^ 2 := by
      intro j
      have hparseval := e.sum_sq_norm_inner_right (T (e j))
      simpa only [Complex.normSq_eq_norm_sq] using hparseval
    rw [Finset.sum_comm]
    simp_rw [h1]
    have h2 : ∀ j : ι, ‖T (e j)‖ ^ 2 = ∑ k : Fin n, ‖⟪b k, T (e j)⟫_ℂ‖ ^ 2 := fun j =>
      (b.sum_sq_norm_inner_right (T (e j))).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : ∀ j : ι, ‖⟪b k, T (e j)⟫_ℂ‖ ^ 2 = ‖⟪e j, T (b k)⟫_ℂ‖ ^ 2 := by
      intro j
      rw [← hT_sym (b k) (e j), ← inner_conj_symm (e j) (T (b k)), RCLike.norm_conj]
    simp_rw [h3]
    rw [e.sum_sq_norm_inner_right (T (b k)), hT_sym.apply_eigenvectorBasis rfl k, norm_smul]
    change (‖(μ k : ℂ)‖ * ‖b k‖) ^ 2 = μ k ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, b.orthonormal.1 k, mul_one, sq_abs]
  rw [hHS_eq]
  let Ige : Finset (Fin n) := Finset.univ.filter fun k => 1 ≤ μ k
  have hcard : r ≤ Ige.card := by
    by_contra hlt
    push Not at hlt
    let Sβ_inv := diagOp (fun i => (Real.sqrt (β i))⁻¹)
    have hSβ_cancel : ∀ y, Sβ (Sβ_inv y) = y := by
      intro y; ext i
      simp only [Sβ, Sβ_inv, diagOp_apply, ← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hβ i)))]
      simp
    let U' := U.map Sβ_inv
    have hU'_dim : Module.finrank ℂ U' = Module.finrank ℂ U :=
      finrank_map_of_injective Sβ_inv U (fun ⟨y₁, _⟩ ⟨y₂, _⟩ h =>
        Subtype.ext (diagOp_injective (fun i => inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hβ i)))) h))
    have hU'_ge : ∀ x ∈ U', ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
      intro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, hyU, rfl⟩
      change ‖Sβ_inv y‖ ^ 2 ≤ (⟪Sβ_inv y, Sβ_inv y + Sβ (M (Sβ (Sβ_inv y)))⟫_ℂ).re
      rw [inner_add_right, Complex.add_re]
      have hself : (⟪Sβ_inv y, Sβ_inv y⟫_ℂ).re = ‖Sβ_inv y‖ ^ 2 := by
        have h1 : ⟪Sβ_inv y, Sβ_inv y⟫_ℂ = ((‖Sβ_inv y‖ ^ 2 : ℝ) : ℂ) := by
          simp [inner_self_eq_norm_sq_to_K]
        rw [h1, Complex.ofReal_re]
      rw [hself, ← hSβ_sym, hSβ_cancel]
      linarith [hU y hyU]
    let P : U' →ₗ[ℂ] ({k // k ∈ Ige} → ℂ) :=
      { toFun := fun x k => (b.repr x.1).ofLp k.1
        map_add' := fun x₁ x₂ => by ext k; simp
        map_smul' := fun c x => by ext k; simp }
    have hdim_lt : Module.finrank ℂ ({k // k ∈ Ige} → ℂ) < Module.finrank ℂ U' := by
      rw [Module.finrank_pi, Fintype.card_coe]
      omega
    have hker_ne : LinearMap.ker P ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim_lt
    obtain ⟨⟨x, hxU'⟩, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hx_ne0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
    have hx_orth : ∀ k ∈ Ige, (b.repr x).ofLp k = 0 := fun k hk => by
      have := congrFun (LinearMap.mem_ker.mp hxker) ⟨k, hk⟩
      simpa [P] using this
    have hTx_re : (⟪x, T x⟫_ℂ).re = ∑ k : Fin n, μ k * ‖(b.repr x).ofLp k‖ ^ 2 :=
      symmetric_quadratic_form_eq hT_sym rfl x
    have hx_norm : ‖x‖ ^ 2 = ∑ k : Fin n, ‖(b.repr x).ofLp k‖ ^ 2 := by
      rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
    have hex_nz : ∃ k₀ : Fin n, (b.repr x).ofLp k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx_ne0
      apply b.repr.injective
      ext k
      simp [hall k]
    rcases hex_nz with ⟨k₀, hk₀⟩
    have hk₀_not : k₀ ∉ Ige := fun hmem => hk₀ (hx_orth k₀ hmem)
    have hμk₀ : μ k₀ < 1 := by
      simp only [Ige, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk₀_not
      exact hk₀_not
    have hstrict : (⟪x, T x⟫_ℂ).re < ‖x‖ ^ 2 := by
      rw [hTx_re, hx_norm]
      refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · intro k _
        by_cases hk : k ∈ Ige
        · rw [hx_orth k hk]; simp
        · simp only [Ige, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
          nlinarith [sq_nonneg ‖(b.repr x).ofLp k‖]
      · have hpos : 0 < ‖(b.repr x).ofLp k₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk₀)
        nlinarith
    linarith [hU'_ge x hxU']
  calc (r : ℝ) ≤ (Ige.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ _k ∈ Ige, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ Ige, (μ k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Ige, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        nlinarith
    _ ≤ ∑ k : Fin n, (μ k) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (μ k)

/-! ## 6. Finite-dimensional Upper Trial Subspace Lemma -/

lemma upper_trial_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {Q : E →ₗ[ℂ] E} (hQ : Q.IsSymmetric)
    (n m : ℕ) (hdim : Module.finrank ℂ E = n) (hm : m ≤ n) (Z : ℝ)
    (hmin : ∀ S : Submodule ℂ E, Module.finrank ℂ S = m →
      ¬ (∃ M : ℝ, M < Z ∧ ∀ h ∈ S, (⟪h, Q h⟫_ℂ).re ≤ M * ‖h‖ ^ 2)) :
    ∃ U : Submodule ℂ E, n + 1 - m ≤ Module.finrank ℂ U ∧
      ∀ h ∈ U, Z * ‖h‖ ^ 2 ≤ (⟪h, Q h⟫_ℂ).re := by
  set b := hQ.eigenvectorBasis hdim
  set μ := hQ.eigenvalues hdim
  have hrepr_b : ∀ (j i : Fin n), (b.repr (b j)).ofLp i = if i = j then 1 else 0 := by
    intro j i
    rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal i j]
  let Ilt : Finset (Fin n) := Finset.univ.filter fun i => μ i < Z
  have hIlt_lt : Ilt.card < m := by
    by_contra hge
    push Not at hge
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hge
    let S : Submodule ℂ E := Submodule.span ℂ (b '' (J : Set (Fin n)))
    have hS_dim : Module.finrank ℂ S = m := by
      have hind : LinearIndependent ℂ (fun j : J => b j.1) :=
        b.toBasis.linearIndependent.comp (fun j : J => j.1) Subtype.val_injective
      have hsp : Submodule.span ℂ (Set.range fun j : J => b j.1) = S := by
        congr 1; ext x; simp
      rw [← hsp, finrank_span_eq_card hind, Fintype.card_coe, hJcard]
    apply hmin S hS_dim
    by_cases hJne : J.Nonempty
    · let M : ℝ := J.sup' hJne μ
      have hM_lt : M < Z := by
        rw [Finset.sup'_lt_iff]
        intro i hi
        have := hJI hi
        simp only [Ilt, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      refine ⟨M, hM_lt, ?_⟩
      intro h hhS
      have horth : ∀ i : Fin n, i ∉ J → (b.repr h).ofLp i = 0 := by
        intro i hi
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hhS
        · rintro _ ⟨j, hj, rfl⟩
          have hne : i ≠ j := fun h => hi (h ▸ hj)
          rw [hrepr_b j i, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro a x _ hx; simp [hx]
      rw [symmetric_quadratic_form_eq hQ hdim h, ← b.repr.norm_map h, PiLp.norm_sq_eq_of_L2,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ J
      · exact mul_le_mul_of_nonneg_right (Finset.le_sup' μ hi) (sq_nonneg _)
      · rw [horth i hi]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      subst hJne
      refine ⟨Z - 1, by linarith, ?_⟩
      intro h hhS
      have h0 : h = 0 := by simpa [S] using hhS
      subst h0; simp
  let Ige : Finset (Fin n) := Finset.univ \ Ilt
  let U : Submodule ℂ E := Submodule.span ℂ (b '' (Ige : Set (Fin n)))
  have hU_dim : Module.finrank ℂ U = Ige.card := by
    have hind : LinearIndependent ℂ (fun j : Ige => b j.1) :=
      b.toBasis.linearIndependent.comp (fun j : Ige => j.1) Subtype.val_injective
    have hsp : Submodule.span ℂ (Set.range fun j : Ige => b j.1) = U := by
      congr 1; ext x; simp
    rw [← hsp, finrank_span_eq_card hind, Fintype.card_coe]
  have hIge_card : n + 1 - m ≤ Ige.card := by
    have hcard : Ige.card = n - Ilt.card := by
      simp [Ige, Finset.card_sdiff]
    omega
  refine ⟨U, hU_dim ▸ hIge_card, ?_⟩
  intro h hhU
  have horth : ∀ i : Fin n, i ∉ Ige → (b.repr h).ofLp i = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hhU
    · rintro _ ⟨j, hj, rfl⟩
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [hrepr_b j i, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  rw [symmetric_quadratic_form_eq hQ hdim h, ← b.repr.norm_map h, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ Ige
  · have hμge : Z ≤ μ i := by
      simp only [Ige, Ilt, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt] at hi
      exact hi
    exact mul_le_mul_of_nonneg_right hμge (sq_nonneg _)
  · rw [horth i hi]; simp

/-! ## 7. Real transverse polarization basis and projector trace identity -/

lemma exists_polBasis (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    ∃ e : Fin 2 → (Fin 3 → ℝ),
      (∀ a b : Fin 2, ∑ r : Fin 3, e a r * e b r = if a = b then 1 else 0) ∧
      (∀ a : Fin 2, ∑ r : Fin 3, p r * e a r = 0) ∧
      (∀ r s : Fin 3,
        (∑ a : Fin 2, e a r * e a s) + p r * p s / (∑ i : Fin 3, (p i) ^ 2) =
          if r = s then 1 else 0) := by
  let vp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p
  have hvp_ne : vp ≠ 0 := fun h => hp (by ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp i) h)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {vp}
  have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hvp_ne
  have horth_dim : Module.finrank ℝ Lᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [hL_dim, finrank_euclideanSpace_fin] at hsum
    omega
  let b := (stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr horth_dim)
  let e : Fin 2 → (Fin 3 → ℝ) := fun a r => (b a : EuclideanSpace ℝ (Fin 3)).ofLp r
  have he_orth : ∀ a b' : Fin 2, ∑ r : Fin 3, e a r * e b' r = if a = b' then 1 else 0 := by
    intro a b'
    have h := orthonormal_iff_ite.mp b.orthonormal a b'
    change ⟪(b a : EuclideanSpace ℝ (Fin 3)), (b b' : EuclideanSpace ℝ (Fin 3))⟫_ℝ = _ at h
    rw [PiLp.inner_apply] at h
    simpa only [e, RCLike.inner_apply, conj_trivial, mul_comm] using h
  have he_perp : ∀ a : Fin 2, ∑ r : Fin 3, p r * e a r = 0 := by
    intro a
    have hmem : (b a : EuclideanSpace ℝ (Fin 3)) ∈ Lᗮ := (b a).2
    have h0 := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton vp)) hmem
    rw [PiLp.inner_apply] at h0
    simpa only [vp, e, RCLike.inner_apply, conj_trivial, mul_comm] using h0
  refine ⟨e, he_orth, he_perp, ?_⟩
  have hnorm_sq : ‖vp‖ ^ 2 = ∑ i : Fin 3, (p i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => by simp [vp]
  have hnorm_pos : 0 < ‖vp‖ := norm_pos_iff.mpr hvp_ne
  let u : EuclideanSpace ℝ (Fin 3) := (‖vp‖⁻¹) • vp
  let v3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
    match i with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => (b 0 : EuclideanSpace ℝ (Fin 3))
    | ⟨2, _⟩ => (b 1 : EuclideanSpace ℝ (Fin 3))
  have hv3_orth : Orthonormal ℝ v3 := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [v3]
    · simp only [↓reduceIte, u, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hnorm_pos]
    · simp only [Fin.mk.injEq, zero_ne_one, ↓reduceIte, u, inner_smul_left, conj_trivial]
      have := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton vp)) (b 0).2
      simp [this]
    · simp only [Fin.mk.injEq, OfNat.zero_ne_ofNat, ↓reduceIte, u, inner_smul_left, conj_trivial]
      have := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton vp)) (b 1).2
      simp [this]
    · simp only [Fin.mk.injEq, one_ne_zero, ↓reduceIte, u, inner_smul_right]
      have := Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton vp)) (b 0).2
      simp [this]
    · change ⟪b 0, b 0⟫_ℝ = if (⟨1, _⟩ : Fin 3) = ⟨1, _⟩ then 1 else 0
      simp
    · change ⟪b 0, b 1⟫_ℝ = if (⟨1, _⟩ : Fin 3) = ⟨2, _⟩ then 1 else 0
      have h01 : ⟪b 0, b 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp b.orthonormal 0 1]
      simp [h01]
    · simp only [Fin.mk.injEq, OfNat.ofNat_ne_zero, ↓reduceIte, u, inner_smul_right]
      have := Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton vp)) (b 1).2
      simp [this]
    · change ⟪b 1, b 0⟫_ℝ = if (⟨2, _⟩ : Fin 3) = ⟨1, _⟩ then 1 else 0
      have h10 : ⟪b 1, b 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp b.orthonormal 1 0]
      simp [h10]
    · change ⟪b 1, b 1⟫_ℝ = if (⟨2, _⟩ : Fin 3) = ⟨2, _⟩ then 1 else 0
      simp
  let bas3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hv3_orth.linearIndependent (by simp)
  let B3 : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    bas3.toOrthonormalBasis (by simpa [bas3] using hv3_orth)
  have hB3_apply : ∀ i : Fin 3, B3 i = v3 i := by
    intro i; simp [B3, bas3]
  intro r s
  have hstd := B3.sum_inner_mul_inner (EuclideanSpace.basisFun (Fin 3) ℝ r)
      (EuclideanSpace.basisFun (Fin 3) ℝ s)
  rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal r s] at hstd
  have hcoord : ∀ (w : EuclideanSpace ℝ (Fin 3)) (t : Fin 3),
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ t, w⟫_ℝ = w.ofLp t := by
    intro w t
    simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hcoord' : ∀ (w : EuclideanSpace ℝ (Fin 3)) (t : Fin 3),
      ⟪w, EuclideanSpace.basisFun (Fin 3) ℝ t⟫_ℝ = w.ofLp t := by
    intro w t; rw [real_inner_comm, hcoord]
  rw [Fin.sum_univ_three] at hstd
  simp only [hB3_apply, hcoord, hcoord'] at hstd
  change (u.ofLp r) * (u.ofLp s) + e 0 r * e 0 s + e 1 r * e 1 s = if r = s then 1 else 0 at hstd
  rw [Fin.sum_univ_two]
  have hu_term : u.ofLp r * u.ofLp s = p r * p s / ∑ i : Fin 3, (p i) ^ 2 := by
    rw [← hnorm_sq]
    change (‖vp‖⁻¹ * p r) * (‖vp‖⁻¹ * p s) = p r * p s / ‖vp‖ ^ 2
    field_simp [ne_of_gt hnorm_pos]
  rw [← hu_term]
  linarith [hstd]

lemma projector_trace_identity (p q : Fin 3 → ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (ep eq : Fin 2 → (Fin 3 → ℝ))
    (hcp : ∀ r s : Fin 3, (∑ a : Fin 2, ep a r * ep a s) + p r * p s / (∑ i : Fin 3, (p i) ^ 2) = if r = s then 1 else 0)
    (hcq : ∀ r s : Fin 3, (∑ b : Fin 2, eq b r * eq b s) + q r * q s / (∑ i : Fin 3, (q i) ^ 2) = if r = s then 1 else 0) :
    ∑ a : Fin 2, ∑ b : Fin 2, (∑ r : Fin 3, ep a r * eq b r) ^ 2 =
      1 + (∑ r : Fin 3, p r * q r) ^ 2 / ((∑ i : Fin 3, (p i) ^ 2) * (∑ i : Fin 3, (q i) ^ 2)) := by
  set dp := ∑ i : Fin 3, (p i) ^ 2
  set dq := ∑ i : Fin 3, (q i) ^ 2
  have hdp_pos : 0 < dp := by
    have : ∃ i, p i ≠ 0 := by
      by_contra h; push Not at h; exact hp (funext h)
    rcases this with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg (p j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hdq_pos : 0 < dq := by
    have : ∃ i, q i ≠ 0 := by
      by_contra h; push Not at h; exact hq (funext h)
    rcases this with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg (q j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hPp : ∀ r s : Fin 3, (∑ a : Fin 2, ep a r * ep a s) = (if r = s then 1 else 0) - p r * p s / dp :=
    fun r s => eq_sub_of_add_eq (hcp r s)
  have hPq : ∀ r s : Fin 3, (∑ b : Fin 2, eq b r * eq b s) = (if r = s then 1 else 0) - q r * q s / dq :=
    fun r s => eq_sub_of_add_eq (hcq r s)
  have hlhs : ∑ a : Fin 2, ∑ b : Fin 2, (∑ r : Fin 3, ep a r * eq b r) ^ 2 =
      ∑ r : Fin 3, ∑ s : Fin 3, (∑ a : Fin 2, ep a r * ep a s) * (∑ b : Fin 2, eq b r * eq b s) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    trans (∑ a : Fin 2, ∑ b : Fin 2, ∑ r : Fin 3, ∑ s : Fin 3, (ep a r * ep a s) * (eq b r * eq b s))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.sum_comm]
      trans (∑ b : Fin 2, ∑ r : Fin 3, ∑ a : Fin 2, ∑ s : Fin 3, (ep a r * ep a s) * (eq b r * eq b s))
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      trans (∑ a : Fin 2, ∑ s : Fin 3, ∑ b : Fin 2, (ep a r * ep a s) * (eq b r * eq b s))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [Finset.sum_comm]
  rw [hlhs]
  simp_rw [hPp, hPq]
  simp only [Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
  have hdp_eq : dp = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by simp [dp, Fin.sum_univ_three]
  have hdq_eq : dq = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by simp [dq, Fin.sum_univ_three]
  have hdp_ne : dp ≠ 0 := ne_of_gt hdp_pos
  have hdq_ne : dq ≠ 0 := ne_of_gt hdq_pos
  rw [hdp_eq] at hdp_ne ⊢
  rw [hdq_eq] at hdq_ne ⊢
  field_simp [hdp_ne, hdq_ne]
  ring

end

end PC001936.Spectral

namespace PC001936.Operators

open PC001936 PC001936.Proof PC001936.EmptyLattice PC001936.Spectral PC001936Cert MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## 1. Mode-Polarization Hilbert Space `EuclideanSpace ℂ ({m // m ∈ M} × Fin 2)` -/

lemma wavevecReal_ne_zero {k : Coordinates} (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode) :
    wavevecReal k m ≠ 0 := by
  rw [ne_eq, wavevecReal_eq_zero_iff hk]
  tauto

def polBasisOf (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode) :
    Fin 2 → (Fin 3 → ℝ) :=
  Classical.choose (exists_polBasis (wavevecReal k m) (wavevecReal_ne_zero hk hk0 m))

lemma polBasisOf_orth (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode)
    (a b : Fin 2) :
    ∑ r : Fin 3, polBasisOf k hk hk0 m a r * polBasisOf k hk hk0 m b r =
      if a = b then 1 else 0 :=
  (Classical.choose_spec (exists_polBasis (wavevecReal k m) (wavevecReal_ne_zero hk hk0 m))).1 a b

lemma polBasisOf_perp (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode)
    (a : Fin 2) :
    ∑ r : Fin 3, wavevecReal k m r * polBasisOf k hk hk0 m a r = 0 :=
  (Classical.choose_spec (exists_polBasis (wavevecReal k m) (wavevecReal_ne_zero hk hk0 m))).2.1 a

lemma polBasisOf_complete (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode)
    (r s : Fin 3) :
    (∑ a : Fin 2, polBasisOf k hk hk0 m a r * polBasisOf k hk hk0 m a s) +
      wavevecReal k m r * wavevecReal k m s / waveSq k m =
    if r = s then 1 else 0 :=
  (Classical.choose_spec (exists_polBasis (wavevecReal k m) (wavevecReal_ne_zero hk hk0 m))).2.2 r s

lemma polBasisOf_trace (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m₁ m₂ : Mode) :
    ∑ a : Fin 2, ∑ b : Fin 2,
      (∑ r : Fin 3, polBasisOf k hk hk0 m₁ a r * polBasisOf k hk hk0 m₂ b r) ^ 2 =
    1 + (∑ r : Fin 3, wavevecReal k m₁ r * wavevecReal k m₂ r) ^ 2 /
        (waveSq k m₁ * waveSq k m₂) :=
  projector_trace_identity (wavevecReal k m₁) (wavevecReal k m₂)
    (wavevecReal_ne_zero hk hk0 m₁) (wavevecReal_ne_zero hk hk0 m₂)
    (polBasisOf k hk hk0 m₁) (polBasisOf k hk hk0 m₂)
    (polBasisOf_complete k hk hk0 m₁) (polBasisOf_complete k hk hk0 m₂)

abbrev ModeIdx (M : Finset Mode) := {m // m ∈ M} × Fin 2
abbrev ModeSpace (M : Finset Mode) := EuclideanSpace ℂ (ModeIdx M)

def modeEquiv (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (M : Finset Mode) :
    ModeSpace M ≃ₗ[ℂ] supportedOn k M where
  toFun x :=
    ⟨∑ m : M, Finsupp.single m.1 (fun r => ∑ a : Fin 2, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ)),
      by
        refine ⟨(mem_transverse_iff k _).mpr fun n => ?_, fun n hn => ?_⟩
        · rw [Finsupp.finsetSum_apply]
          by_cases hnm : n ∈ M
          · have hval : (∑ m : M, (Finsupp.single m.1 (fun r =>
                ∑ a : Fin 2, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ))) n) =
                fun r => ∑ a : Fin 2, x.ofLp (⟨n, hnm⟩, a) * (polBasisOf k hk hk0 n a r : ℂ) := by
              rw [Finset.sum_eq_single ⟨n, hnm⟩]
              · simp
              · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hval]
            simp_rw [wavevector_eq_ofReal, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun a _ => ?_
            have h1 : ∑ r : Fin 3, (wavevecReal k n r : ℂ) * (x.ofLp (⟨n, hnm⟩, a) * (polBasisOf k hk hk0 n a r : ℂ)) =
                x.ofLp (⟨n, hnm⟩, a) * ((∑ r : Fin 3, wavevecReal k n r * polBasisOf k hk hk0 n a r : ℝ) : ℂ) := by
              push_cast [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [h1, polBasisOf_perp k hk hk0 n a, Complex.ofReal_zero, mul_zero]
          · have hval : (∑ m : M, (Finsupp.single m.1 (fun r =>
                ∑ a : Fin 2, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ))) n) = 0 :=
              Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hnm (h ▸ b.2))
            rw [hval]; simp
        · rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hn (h ▸ b.2))⟩
  invFun h := WithLp.toLp 2 fun idx =>
    ∑ r : Fin 3, (polBasisOf k hk hk0 idx.1.1 idx.2 r : ℂ) * h.1 idx.1.1 r
  map_add' x y := by
    ext n r
    simp only [Submodule.coe_add, Finsupp.add_apply, Pi.add_apply,
      Finsupp.finsetSum_apply, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmn : m.1 = n
    · subst hmn; simp [add_mul, Finset.sum_add_distrib]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), Finsupp.single_eq_of_ne (Ne.symm hmn),
        Finsupp.single_eq_of_ne (Ne.symm hmn)]
      simp
  map_smul' c x := by
    ext n r
    simp only [SetLike.val_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.finsetSum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmn : m.1 = n
    · subst hmn
      simp only [Finsupp.single_eq_same, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      refine Finset.sum_congr rfl fun a _ => by ring
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), Finsupp.single_eq_of_ne (Ne.symm hmn)]
      simp
  left_inv x := by
    ext ⟨m, a⟩
    change ∑ r : Fin 3, (polBasisOf k hk hk0 m.1 a r : ℂ) *
      ((∑ m' : M, Finsupp.single m'.1 (fun s => ∑ b : Fin 2, x.ofLp (m', b) * (polBasisOf k hk hk0 m'.1 b s : ℂ))) m.1 r) =
      x.ofLp (m, a)
    have hval : (∑ m' : M, Finsupp.single m'.1 (fun s =>
        ∑ b : Fin 2, x.ofLp (m', b) * (polBasisOf k hk hk0 m'.1 b s : ℂ))) m.1 =
        fun s => ∑ b : Fin 2, x.ofLp (m, b) * (polBasisOf k hk hk0 m.1 b s : ℂ) := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
      · simp
      · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hval]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 2,
        ∑ r : Fin 3, (polBasisOf k hk hk0 m.1 a r : ℂ) * (x.ofLp (m, b) * (polBasisOf k hk hk0 m.1 b r : ℂ)) =
        x.ofLp (m, b) * ((∑ r : Fin 3, polBasisOf k hk hk0 m.1 a r * polBasisOf k hk hk0 m.1 b r : ℝ) : ℂ) := by
      intro b; push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hinner, polBasisOf_orth]
    fin_cases a <;> simp
  right_inv h := by
    ext n s
    change (∑ m : M, Finsupp.single m.1 (fun r => ∑ a : Fin 2,
      (∑ t : Fin 3, (polBasisOf k hk hk0 m.1 a t : ℂ) * h.1 m.1 t) *
        (polBasisOf k hk hk0 m.1 a r : ℂ))) n s = h.1 n s
    rw [Finsupp.finsetSum_apply]
    by_cases hn : n ∈ M
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp only [Finsupp.single_eq_same]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ t : Fin 3,
            ∑ a : Fin 2, (polBasisOf k hk hk0 n a t : ℂ) * h.1 n t * (polBasisOf k hk hk0 n a s : ℂ) =
            ((∑ a : Fin 2, polBasisOf k hk hk0 n a t * polBasisOf k hk hk0 n a s : ℝ) : ℂ) * h.1 n t := by
          intro t; push_cast [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hterm]
        have hcomp : ∀ t : Fin 3,
            ((∑ a : Fin 2, polBasisOf k hk hk0 n a t * polBasisOf k hk hk0 n a s : ℝ) : ℂ) =
            (if t = s then (1 : ℂ) else 0) -
              ((wavevecReal k n s / waveSq k n : ℝ) : ℂ) * (wavevecReal k n t : ℂ) := by
          intro t
          have hc := polBasisOf_complete k hk hk0 n t s
          have hsub : ∑ a : Fin 2, polBasisOf k hk hk0 n a t * polBasisOf k hk hk0 n a s =
              (if t = s then (1 : ℝ) else 0) - (wavevecReal k n s / waveSq k n) * wavevecReal k n t := by
            linarith [hc, show wavevecReal k n t * wavevecReal k n s / waveSq k n =
              (wavevecReal k n s / waveSq k n) * wavevecReal k n t by ring]
          rw [hsub]; push_cast; split_ifs <;> simp
        simp_rw [hcomp, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        have hdiv : ∑ t : Fin 3, (wavevecReal k n t : ℂ) * h.1 n t = 0 := by
          have := (mem_transverse_iff k h.1).mp h.2.1 n
          simpa [wavevector_eq_ofReal] using this
        rw [hdiv, mul_zero, sub_zero]
        simp
      · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [h.2.2 n hn]
      have h0 : (∑ m : M, (Finsupp.single m.1 (fun r => ∑ a : Fin 2,
          (∑ t : Fin 3, (polBasisOf k hk hk0 m.1 a t : ℂ) * h.1 m.1 t) *
            (polBasisOf k hk hk0 m.1 a r : ℂ))) n) = 0 :=
        Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hn (h ▸ b.2))
      rw [h0]

lemma modeEquiv_apply_mem (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) (m : M) (r : Fin 3) :
    (modeEquiv k hk hk0 M x).1 m.1 r =
      ∑ a : Fin 2, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ) := by
  change (∑ m' : M, Finsupp.single m'.1 (fun s =>
      ∑ a : Fin 2, x.ofLp (m', a) * (polBasisOf k hk hk0 m'.1 a s : ℂ))) m.1 r = _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · simp
  · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
  · intro h; exact absurd (Finset.mem_univ m) h

lemma modeEquiv_normSq_at_mode (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) (m : M) :
    normSquared ((modeEquiv k hk hk0 M x).1 m.1) = ∑ a : Fin 2, ‖x.ofLp (m, a)‖ ^ 2 := by
  unfold normSquared
  simp_rw [modeEquiv_apply_mem, normSq_eq_re_mul_conj]
  rw [← Complex.re_sum]
  have hsum : ∑ r : Fin 3,
      (∑ a : Fin 2, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ)) *
        starRingEnd ℂ (∑ b : Fin 2, x.ofLp (m, b) * (polBasisOf k hk hk0 m.1 b r : ℂ)) =
      ∑ a : Fin 2, ((‖x.ofLp (m, a)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 2,
        ∑ r : Fin 3, x.ofLp (m, a) * (polBasisOf k hk hk0 m.1 a r : ℂ) *
          (starRingEnd ℂ (x.ofLp (m, b)) * (polBasisOf k hk hk0 m.1 b r : ℂ)) =
        (x.ofLp (m, a) * starRingEnd ℂ (x.ofLp (m, b))) *
          ((∑ r : Fin 3, polBasisOf k hk hk0 m.1 a r * polBasisOf k hk hk0 m.1 b r : ℝ) : ℂ) := by
      intro b; push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hinner, polBasisOf_orth]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Complex.ofReal_one, mul_one]
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Complex.ofReal_re _

lemma modeEquiv_normSq (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) :
    (modeEquiv k hk hk0 M x).1.sum (fun _ a => normSquared a) = ‖x‖ ^ 2 := by
  have hsupp : (modeEquiv k hk hk0 M x).1.support ⊆ M := fun m hm => by
    by_contra hnotM
    exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M x).2.2 m hnotM)
  have h1 : (modeEquiv k hk hk0 M x).1.sum (fun _ a => normSquared a) =
      ∑ m ∈ M, normSquared ((modeEquiv k hk hk0 M x).1 m) :=
    Finset.sum_subset hsupp fun m _ hm => by
      rw [Finsupp.notMem_support_iff.mp hm]; simp [normSquared]
  rw [h1, ← Finset.sum_coe_sort M (fun m => normSquared ((modeEquiv k hk hk0 M x).1 m))]
  simp_rw [modeEquiv_normSq_at_mode]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]

/-! ## 2. Multiplication operator `multOp` and curl operator `curlOp` -/

def fourierCoeff (v : Coordinates → ℝ) (q : Mode) : ℂ :=
  ∫ x in unitCell, (v x : ℂ) * starRingEnd ℂ (planeWave q x)

lemma fourierCoeff_conj (v : Coordinates → ℝ) (q : Mode) :
    starRingEnd ℂ (fourierCoeff v q) = fourierCoeff v (-q) := by
  unfold fourierCoeff
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp [Complex.conj_ofReal, planeWave_conj]

lemma fourierCoeff_zero (v : Coordinates → ℝ) :
    fourierCoeff v 0 = ((∫ x in unitCell, v x : ℝ) : ℂ) := by
  simp only [fourierCoeff, planeWave_zero, map_one, mul_one]
  exact integral_ofReal

lemma fourierCoeff_one_sub (v : Coordinates → ℝ)
    (hvm : AEMeasurable v (volume.restrict unitCell))
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1) {q : Mode} (hq : q ≠ 0) :
    fourierCoeff (fun x => 1 - v x) q = -fourierCoeff v q := by
  unfold fourierCoeff
  have hint1 : IntegrableOn (fun x => starRingEnd ℂ (planeWave q x)) unitCell :=
    integrableOn_continuous (Complex.continuous_conj.comp (continuous_planeWave q))
  have hint2 : IntegrableOn (fun x => (v x : ℂ) * starRingEnd ℂ (planeWave q x)) unitCell := by
    have hsm : AEStronglyMeasurable (fun x => (v x : ℂ) * starRingEnd ℂ (planeWave q x))
        (volume.restrict unitCell) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hvm.aestronglyMeasurable).mul
        (Complex.continuous_conj.comp (continuous_planeWave q)).aestronglyMeasurable
    refine integrableOn_of_bound_unitCell hsm 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 x), Complex.norm_conj,
      norm_planeWave, mul_one]
    exact hv1 x
  have hsub : (fun x => ((1 - v x : ℝ) : ℂ) * starRingEnd ℂ (planeWave q x)) =
      fun x => starRingEnd ℂ (planeWave q x) - (v x : ℂ) * starRingEnd ℂ (planeWave q x) := by
    ext x; push_cast; ring
  rw [hsub, integral_sub hint1 hint2]
  have hzero : ∫ x in unitCell, starRingEnd ℂ (planeWave q x) = 0 := by
    simp_rw [planeWave_conj, integral_planeWave]
    simp [hq]
  rw [hzero, zero_sub]

def multOp (v : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) : ModeSpace M →ₗ[ℂ] ModeSpace M where
  toFun x := WithLp.toLp 2 fun idx₁ =>
    ∑ idx₂ : ModeIdx M,
      ((∑ r : Fin 3, polBasisOf k hk hk0 idx₁.1.1 idx₁.2 r *
          polBasisOf k hk hk0 idx₂.1.1 idx₂.2 r : ℝ) : ℂ) *
        fourierCoeff v (idx₁.1.1 - idx₂.1.1) * x.ofLp idx₂
  map_add' x y := by
    ext idx₁
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext idx₁
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => by ring

lemma multOp_isSymmetric (v : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell)
    (hk0 : k ≠ 0) (M : Finset Mode) :
    (multOp v k hk hk0 M).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, multOp, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_mul, Complex.conj_ofReal, fourierCoeff_conj, neg_sub]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsym : (∑ r : Fin 3, polBasisOf k hk hk0 j.1.1 j.2 r * polBasisOf k hk hk0 i.1.1 i.2 r) =
      (∑ r : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 r * polBasisOf k hk hk0 j.1.1 j.2 r) :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [hsym]; ring

lemma multOp_entry (v : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (i j : ModeIdx M) :
    ⟪EuclideanSpace.basisFun (ModeIdx M) ℂ i,
      multOp v k hk hk0 M (EuclideanSpace.basisFun (ModeIdx M) ℂ j)⟫_ℂ =
    ((∑ r : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 r * polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
      fourierCoeff v (i.1.1 - j.1.1) := by
  have h1 : (EuclideanSpace.basisFun (ModeIdx M) ℂ i).ofLp i = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have h0 : ∀ b : ModeIdx M, b ≠ i → (EuclideanSpace.basisFun (ModeIdx M) ℂ i).ofLp b = 0 :=
    fun b hb => by simp [EuclideanSpace.basisFun_apply, hb]
  have hj1 : (EuclideanSpace.basisFun (ModeIdx M) ℂ j).ofLp j = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have hj0 : ∀ b : ModeIdx M, b ≠ j → (EuclideanSpace.basisFun (ModeIdx M) ℂ j).ofLp b = 0 :=
    fun b hb => by simp [EuclideanSpace.basisFun_apply, hb]
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp only [RCLike.inner_apply, h1, map_one, mul_one]
    change ∑ idx₂ : ModeIdx M, _ * (EuclideanSpace.basisFun (ModeIdx M) ℂ j).ofLp idx₂ = _
    rw [Finset.sum_eq_single j]
    · rw [hj1, mul_one]
    · intro b _ hb; rw [hj0 b hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro b _ hb; simp only [RCLike.inner_apply, h0 b hb, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma multOp_quad_re (v : Coordinates → ℝ)
    (hvm : AEMeasurable v (volume.restrict unitCell))
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) :
    (⟪x, multOp v k hk hk0 M x⟫_ℂ).re =
      ∫ pt in unitCell, v pt *
        normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) := by
  have hint_pw : ∀ q : Mode,
      IntegrableOn (fun pt => (v pt : ℂ) * starRingEnd ℂ (planeWave q pt)) unitCell := by
    intro q
    have hsm : AEStronglyMeasurable (fun pt => (v pt : ℂ) * starRingEnd ℂ (planeWave q pt))
        (volume.restrict unitCell) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hvm.aestronglyMeasurable).mul
        (Complex.continuous_conj.comp (continuous_planeWave q)).aestronglyMeasurable
    refine integrableOn_of_bound_unitCell hsm 1 (Filter.Eventually.of_forall fun pt => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 pt), Complex.norm_conj,
      norm_planeWave, mul_one]
    exact hv1 pt
  -- Expand the integrand as a finite sum over r, i, j
  let coeff (i j : ModeIdx M) : ℂ :=
    ((∑ r : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 r * polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
      (x.ofLp j * starRingEnd ℂ (x.ofLp i))
  have hexpand : ∀ pt : Coordinates,
      v pt * normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) =
      (∑ i : ModeIdx M, ∑ j : ModeIdx M,
        coeff i j * ((v pt : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re := by
    intro pt
    unfold normSquared
    rw [Finset.mul_sum]
    have hstep1 : ∀ r : Fin 3,
        v pt * Complex.normSq ((∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r) =
        (∑ i : ModeIdx M, ∑ j : ModeIdx M,
          ((polBasisOf k hk hk0 i.1.1 i.2 r * polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
            (x.ofLp j * starRingEnd ℂ (x.ofLp i)) *
            ((v pt : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re := by
      intro r
      rw [normSq_eq_re_mul_conj]
      have hre_mul : v pt * ((∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r *
          starRingEnd ℂ ((∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r)).re =
          ((v pt : ℂ) * ((∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r *
            starRingEnd ℂ ((∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r))).re := by
        simp
      rw [hre_mul]
      congr 1
      have hcoord : (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r =
          ∑ j : ModeIdx M, planeWave j.1.1 pt * x.ofLp j * (polBasisOf k hk hk0 j.1.1 j.2 r : ℂ) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_coe_sort M (fun m => planeWave m pt * (modeEquiv k hk hk0 M x).1 m r),
            Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [modeEquiv_apply_mem, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hcoord, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpw : planeWave j.1.1 pt * starRingEnd ℂ (planeWave i.1.1 pt) =
          starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt) := by
        rw [planeWave_mul_conj, planeWave_conj, neg_sub]
      simp only [map_mul, Complex.conj_ofReal]
      calc (v pt : ℂ) * (planeWave j.1.1 pt * x.ofLp j * (polBasisOf k hk hk0 j.1.1 j.2 r : ℂ) *
              (starRingEnd ℂ (planeWave i.1.1 pt) * starRingEnd ℂ (x.ofLp i) * (polBasisOf k hk hk0 i.1.1 i.2 r : ℂ)))
          = ((polBasisOf k hk hk0 i.1.1 i.2 r * polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
              (x.ofLp j * starRingEnd ℂ (x.ofLp i)) *
              ((v pt : ℂ) * (planeWave j.1.1 pt * starRingEnd ℂ (planeWave i.1.1 pt))) := by
            push_cast; ring
        _ = _ := by rw [hpw]
    simp_rw [hstep1, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hexpand]
  have hint_all : IntegrableOn (fun pt => ∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((v pt : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))) unitCell :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)
  have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all
  change (∫ pt in unitCell, (∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((v pt : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re) =
    (∫ pt in unitCell, ∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((v pt : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re at hcomm
  rw [hcomm]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, multOp, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [coeff, fourierCoeff]
  ring

lemma multOp_bounds (v : Coordinates → ℝ)
    (hvm : AEMeasurable v (volume.restrict unitCell))
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) :
    0 ≤ (⟪x, multOp v k hk hk0 M x⟫_ℂ).re ∧ (⟪x, multOp v k hk hk0 M x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  rw [multOp_quad_re v hvm hv0 hv1 k hk hk0 M x]
  refine ⟨integral_nonneg fun pt => mul_nonneg (hv0 pt) (normSquared_nonneg _), ?_⟩
  have hcont : Continuous (fun pt => normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m)) := by
    unfold normSquared
    refine continuous_finsetSum _ fun r _ => Complex.continuous_normSq.comp ?_
    have hcomp : (fun pt => (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) r) =
        fun pt => ∑ m ∈ M, planeWave m pt * (modeEquiv k hk hk0 M x).1 m r := by
      ext pt; simp [Finset.sum_apply]
    rw [hcomp]
    exact continuous_finsetSum _ fun m _ => (continuous_planeWave m).mul continuous_const
  have hint2 : IntegrableOn (fun pt => normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m)) unitCell :=
    integrableOn_continuous hcont
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact unitCell).exists_bound_of_continuousOn hcont.continuousOn
  have hint1 : IntegrableOn (fun pt => v pt * normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m)) unitCell := by
    refine integrableOn_of_bound_unitCell (hvm.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (max B 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with pt hpt
    have hnb := hB pt hpt
    rw [Real.norm_of_nonneg (normSquared_nonneg _)] at hnb
    rw [Real.norm_of_nonneg (mul_nonneg (hv0 pt) (normSquared_nonneg _))]
    calc v pt * normSquared _ ≤ 1 * normSquared _ := mul_le_mul_of_nonneg_right (hv1 pt) (normSquared_nonneg _)
      _ = normSquared _ := one_mul _
      _ ≤ B := hnb
      _ ≤ max B 0 := le_max_left _ _
  have hle : ∫ pt in unitCell, v pt * normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) ≤
      ∫ pt in unitCell, normSquared (∑ m ∈ M, planeWave m pt • (modeEquiv k hk hk0 M x).1 m) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Icc fun pt _ =>
      mul_le_of_le_one_left (normSquared_nonneg _) (hv1 pt)
  rw [integral_normSquared_fourierSum] at hle
  have hnorm_eq : ∑ m ∈ M, normSquared ((modeEquiv k hk hk0 M x).1 m) = ‖x‖ ^ 2 := by
    rw [← modeEquiv_normSq k hk hk0 M x]
    have hsupp : (modeEquiv k hk hk0 M x).1.support ⊆ M := fun m hm => by
      by_contra hnotM
      exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M x).2.2 m hnotM)
    exact (Finset.sum_subset hsupp fun m _ hm => by
      rw [Finsupp.notMem_support_iff.mp hm]; simp [normSquared]).symm
  rwa [hnorm_eq] at hle

/-! ## 3. Curl operator `curlOp` on `ModeSpace M` for the upper trial space -/

def curlPol (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0) (m : Mode) (a : Fin 2) :
    Amplitude :=
  crossProduct (wavevector k m) (fun r => (polBasisOf k hk hk0 m a r : ℂ))

def curlOp (ε : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) : ModeSpace M →ₗ[ℂ] ModeSpace M where
  toFun x := WithLp.toLp 2 fun idx₁ =>
    ∑ idx₂ : ModeIdx M,
      (∑ r : Fin 3, starRingEnd ℂ (curlPol k hk hk0 idx₁.1.1 idx₁.2 r) *
          curlPol k hk hk0 idx₂.1.1 idx₂.2 r) *
        fourierCoeff (fun pt => (ε pt)⁻¹) (idx₁.1.1 - idx₂.1.1) * x.ofLp idx₂
  map_add' x y := by
    ext idx₁; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext idx₁; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => by ring

lemma curlOp_isSymmetric (ε : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell)
    (hk0 : k ≠ 0) (M : Finset Mode) :
    (curlOp ε k hk hk0 M).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, curlOp, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_mul, fourierCoeff_conj, neg_sub]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.conj_conj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma curlOp_quad_re {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (x : ModeSpace M) :
    (⟪x, curlOp ε k hk hk0 M x⟫_ℂ).re =
      ∫ pt in unitCell, (ε pt)⁻¹ * normSquared (blochCurl k (modeEquiv k hk hk0 M x).1 pt) := by
  have hint_pw : ∀ q : Mode,
      IntegrableOn (fun pt => (((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave q pt)) unitCell := by
    intro q
    have hsm : AEStronglyMeasurable (fun pt => (((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave q pt))
        (volume.restrict unitCell) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hε.2.1.inv.aestronglyMeasurable).mul
        (Complex.continuous_conj.comp (continuous_planeWave q)).aestronglyMeasurable
    refine integrableOn_of_bound_unitCell hsm 1 ?_
    filter_upwards [hε.2.2] with pt hpt
    have hnn : 0 ≤ (ε pt)⁻¹ := inv_nonneg.mpr (by linarith [hpt.1])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_conj,
      norm_planeWave, mul_one]
    exact inv_le_one_of_one_le₀ hpt.1
  let coeff (i j : ModeIdx M) : ℂ :=
    (∑ r : Fin 3, starRingEnd ℂ (curlPol k hk hk0 i.1.1 i.2 r) * curlPol k hk hk0 j.1.1 j.2 r) *
      (x.ofLp j * starRingEnd ℂ (x.ofLp i))
  have hcurl_expand : ∀ pt : Coordinates, ∀ r : Fin 3,
      blochCurl k (modeEquiv k hk hk0 M x).1 pt r =
      ∑ j : ModeIdx M, planeWave j.1.1 pt * x.ofLp j * curlPol k hk hk0 j.1.1 j.2 r := by
    intro pt r
    unfold blochCurl
    have hsupp : (modeEquiv k hk hk0 M x).1.support ⊆ M := fun m hm => by
      by_contra hnotM
      exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M x).2.2 m hnotM)
    have hsum_M : (modeEquiv k hk hk0 M x).1.sum (fun m a => planeWave m pt • crossProduct (wavevector k m) a) =
        ∑ m ∈ M, planeWave m pt • crossProduct (wavevector k m) ((modeEquiv k hk hk0 M x).1 m) :=
      Finset.sum_subset hsupp fun m _ hm => by
        rw [Finsupp.notMem_support_iff.mp hm]; simp
    rw [hsum_M, Finset.sum_apply, ← Finset.sum_coe_sort M (fun m =>
        (planeWave m pt • crossProduct (wavevector k m) ((modeEquiv k hk hk0 M x).1 m)) r),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hamp : (modeEquiv k hk hk0 M x).1 m.1 =
        ∑ a : Fin 2, x.ofLp (m, a) • (fun s => (polBasisOf k hk hk0 m.1 a s : ℂ)) := by
      ext s; rw [modeEquiv_apply_mem]; simp [Finset.sum_apply]
    rw [hamp, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by simp only [curlPol]; ring
  have hexpand : ∀ pt : Coordinates,
      (ε pt)⁻¹ * normSquared (blochCurl k (modeEquiv k hk hk0 M x).1 pt) =
      (∑ i : ModeIdx M, ∑ j : ModeIdx M,
        coeff i j * ((((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re := by
    intro pt
    unfold normSquared
    rw [Finset.mul_sum]
    have hstep1 : ∀ r : Fin 3,
        (ε pt)⁻¹ * Complex.normSq (blochCurl k (modeEquiv k hk hk0 M x).1 pt r) =
        (∑ i : ModeIdx M, ∑ j : ModeIdx M,
          (starRingEnd ℂ (curlPol k hk hk0 i.1.1 i.2 r) * curlPol k hk hk0 j.1.1 j.2 r) *
            (x.ofLp j * starRingEnd ℂ (x.ofLp i)) *
            ((((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re := by
      intro r
      rw [normSq_eq_re_mul_conj]
      have hre_mul : (ε pt)⁻¹ * (blochCurl k (modeEquiv k hk hk0 M x).1 pt r *
          starRingEnd ℂ (blochCurl k (modeEquiv k hk hk0 M x).1 pt r)).re =
          ((((ε pt)⁻¹ : ℝ) : ℂ) * (blochCurl k (modeEquiv k hk hk0 M x).1 pt r *
            starRingEnd ℂ (blochCurl k (modeEquiv k hk hk0 M x).1 pt r))).re := by
        simp
      rw [hre_mul]
      congr 1
      rw [hcurl_expand pt r, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpw : planeWave j.1.1 pt * starRingEnd ℂ (planeWave i.1.1 pt) =
          starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt) := by
        rw [planeWave_mul_conj, planeWave_conj, neg_sub]
      simp only [map_mul]
      calc ((((ε pt)⁻¹ : ℝ) : ℂ)) * (planeWave j.1.1 pt * x.ofLp j * curlPol k hk hk0 j.1.1 j.2 r *
              (starRingEnd ℂ (planeWave i.1.1 pt) * starRingEnd ℂ (x.ofLp i) *
                starRingEnd ℂ (curlPol k hk hk0 i.1.1 i.2 r)))
          = (starRingEnd ℂ (curlPol k hk hk0 i.1.1 i.2 r) * curlPol k hk hk0 j.1.1 j.2 r) *
              (x.ofLp j * starRingEnd ℂ (x.ofLp i)) *
              ((((ε pt)⁻¹ : ℝ) : ℂ) * (planeWave j.1.1 pt * starRingEnd ℂ (planeWave i.1.1 pt))) := by ring
        _ = _ := by rw [hpw]
    simp_rw [hstep1, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff, Finset.sum_mul]
  simp_rw [hexpand]
  have hint_all : IntegrableOn (fun pt => ∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))) unitCell :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)
  have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all
  change (∫ pt in unitCell, (∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re) =
    (∫ pt in unitCell, ∑ i : ModeIdx M, ∑ j : ModeIdx M,
      coeff i j * ((((ε pt)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (planeWave (i.1.1 - j.1.1) pt))).re at hcomm
  rw [hcomm]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, curlOp, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_pw (i.1.1 - j.1.1)).const_mul (coeff i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [coeff, fourierCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

/-! ## 4. Unified Hilbert-Schmidt block expansion for `M = Y (W_v - v̄ I) - diag A` -/

lemma hs_block_expansion (v : Coordinates → ℝ) (vbar Y : ℝ)
    (hvbar : fourierCoeff v 0 = (vbar : ℂ))
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (A βm : Mode → ℝ) (hβ : ∀ m ∈ M, 0 < βm m)
    (U : Submodule ℂ (ModeSpace M)) (r : ℕ) (hr : r ≤ Module.finrank ℂ U)
    (hU : ∀ y ∈ U,
      ∑ idx : ModeIdx M, A idx.1.1 * ‖y.ofLp idx‖ ^ 2 ≤
        Y * ((⟪y, multOp v k hk hk0 M y⟫_ℂ).re - vbar * ‖y‖ ^ 2)) :
    (r : ℝ) ≤
      (∑ m ∈ M, 2 * (1 - βm m * A m) ^ 2) +
      Y ^ 2 * ∑ m₁ ∈ M, ∑ m₂ ∈ M,
        if m₁ = m₂ then 0
        else βm m₁ * βm m₂ *
          (1 + (∑ s : Fin 3, wavevecReal k m₁ s * wavevecReal k m₂ s) ^ 2 /
            (waveSq k m₁ * waveSq k m₂)) *
          Complex.normSq (fourierCoeff v (m₁ - m₂)) := by
  let W := multOp v k hk hk0 M
  let Mop : ModeSpace M →ₗ[ℂ] ModeSpace M :=
    (Y : ℂ) • (W - (vbar : ℂ) • LinearMap.id) - diagOp (fun idx : ModeIdx M => A idx.1.1)
  have hMop_sym : Mop.IsSymmetric := by
    intro x y
    change ⟪(Y : ℂ) • (W x - (vbar : ℂ) • x) - diagOp (fun idx : ModeIdx M => A idx.1.1) x, y⟫_ℂ =
      ⟪x, (Y : ℂ) • (W y - (vbar : ℂ) • y) - diagOp (fun idx : ModeIdx M => A idx.1.1) y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      multOp_isSymmetric v k hk hk0 M x y, diagOp_isSymmetric _ x y]
  have hU_nonneg : ∀ y ∈ U, 0 ≤ (⟪y, Mop y⟫_ℂ).re := by
    intro y hy
    change 0 ≤ (⟪y, (Y : ℂ) • (W y - (vbar : ℂ) • y) - diagOp (fun idx : ModeIdx M => A idx.1.1) y⟫_ℂ).re
    rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_sub_right, Complex.sub_re, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_diagOp_re]
    have hself : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      have h1 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [h1, Complex.ofReal_re]
    rw [hself]
    linarith [hU y hy]
  have hβ' : ∀ idx : ModeIdx M, 0 < βm idx.1.1 := fun idx => hβ idx.1.1 idx.1.2
  have hhs := hilbert_schmidt_lower_bound Mop hMop_sym (fun idx => βm idx.1.1) hβ' U r hr hU_nonneg
  dsimp only at hhs
  refine hhs.trans (le_of_eq ?_)
  set Sβ := diagOp (fun idx : ModeIdx M => Real.sqrt (βm idx.1.1))
  set T := LinearMap.id + Sβ.comp (Mop.comp Sβ)
  set e := EuclideanSpace.basisFun (ModeIdx M) ℂ
  have hSβ_basis : ∀ idx : ModeIdx M, Sβ (e idx) = (Real.sqrt (βm idx.1.1) : ℂ) • e idx := by
    intro idx; ext j
    simp only [Sβ, e, diagOp_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases hji : j = idx
    · subst hji; simp
    · simp [hji]
  have hT_entry : ∀ i j : ModeIdx M,
      ⟪e i, T (e j)⟫_ℂ =
        if i.1 = j.1 then
          if i.2 = j.2 then ((1 - βm i.1.1 * A i.1.1 : ℝ) : ℂ) else 0
        else
          ((Y * Real.sqrt (βm i.1.1) * Real.sqrt (βm j.1.1) *
            (∑ s : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 s * polBasisOf k hk hk0 j.1.1 j.2 s) : ℝ) : ℂ) *
            fourierCoeff v (i.1.1 - j.1.1) := by
    intro i j
    change ⟪e i, e j + Sβ (Mop (Sβ (e j)))⟫_ℂ = _
    rw [inner_add_right, ← diagOp_isSymmetric _ (e i), hSβ_basis i, hSβ_basis j,
      inner_smul_left, map_smul, inner_smul_right, Complex.conj_ofReal]
    have hMij : ⟪e i, Mop (e j)⟫_ℂ =
        (Y : ℂ) * (⟪e i, W (e j)⟫_ℂ - (vbar : ℂ) * ⟪e i, e j⟫_ℂ) -
          (A j.1.1 : ℂ) * ⟪e i, e j⟫_ℂ := by
      change ⟪e i, (Y : ℂ) • (W (e j) - (vbar : ℂ) • e j) - diagOp (fun idx : ModeIdx M => A idx.1.1) (e j)⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]
      congr 1
      have hD : diagOp (fun idx : ModeIdx M => A idx.1.1) (e j) = (A j.1.1 : ℂ) • e j := by
        ext idx; simp only [diagOp_apply, PiLp.smul_apply, smul_eq_mul, e,
          EuclideanSpace.basisFun_apply]
        by_cases hj : idx = j <;> simp [hj]
      rw [hD, inner_smul_right]
    rw [hMij, multOp_entry v k hk hk0 M i j, orthonormal_iff_ite.mp e.orthonormal i j]
    by_cases hm : i.1 = j.1
    · simp only [hm, ↓reduceIte]
      rw [sub_self, hvbar, polBasisOf_orth]
      have hsqrt : Real.sqrt (βm j.1.1) * Real.sqrt (βm j.1.1) = βm j.1.1 :=
        Real.mul_self_sqrt (le_of_lt (hβ j.1.1 j.1.2))
      by_cases ha : i.2 = j.2
      · have hij : i = j := Prod.ext hm ha
        simp only [hij, ↓reduceIte]
        push_cast
        have : (Real.sqrt (βm j.1.1) : ℂ) * ((Real.sqrt (βm j.1.1) : ℂ) * (-(A j.1.1 : ℂ))) =
            -((βm j.1.1 * A j.1.1 : ℝ) : ℂ) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, hsqrt]; push_cast; ring
        simp only [one_mul, mul_one, sub_self, mul_zero, zero_sub]
        rw [this]; push_cast; ring
      · have hij : i ≠ j := fun h => ha (congrArg Prod.snd h)
        simp [hij, ha]
    · have hij : i ≠ j := fun h => hm (congrArg Prod.fst h)
      simp only [hm, hij, ↓reduceIte, mul_zero, sub_zero]
      push_cast; ring
  simp_rw [hT_entry]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Swap sum order to ∑ m₁ : M, ∑ m₂ : M, ∑ a : Fin 2, ∑ b : Fin 2, ...
  trans (∑ m₁ : M, ∑ m₂ : M, ∑ a : Fin 2, ∑ b : Fin 2,
      Complex.normSq (if m₁ = m₂ then
        if a = b then ((1 - βm m₁.1 * A m₁.1 : ℝ) : ℂ) else 0
      else
        ((Y * Real.sqrt (βm m₁.1) * Real.sqrt (βm m₂.1) *
          (∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) : ℝ) : ℂ) *
          fourierCoeff v (m₁.1 - m₂.1)))
  · refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
  -- Split into m₁ = m₂ (diagonal) and m₁ ≠ m₂ (off-diagonal)
  have hsplit_inner : ∀ m₁ m₂ : M,
      (∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq (if m₁ = m₂ then
          if a = b then ((1 - βm m₁.1 * A m₁.1 : ℝ) : ℂ) else 0
        else
          ((Y * Real.sqrt (βm m₁.1) * Real.sqrt (βm m₂.1) *
            (∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) : ℝ) : ℂ) *
            fourierCoeff v (m₁.1 - m₂.1))) =
      (if m₁ = m₂ then 2 * (1 - βm m₁.1 * A m₁.1) ^ 2 else 0) +
      (if m₁ = m₂ then 0 else Y ^ 2 * (βm m₁.1 * βm m₂.1 *
        (1 + (∑ s : Fin 3, wavevecReal k m₁.1 s * wavevecReal k m₂.1 s) ^ 2 /
          (waveSq k m₁.1 * waveSq k m₂.1)) *
        Complex.normSq (fourierCoeff v (m₁.1 - m₂.1)))) := by
    intro m₁ m₂
    by_cases hm : m₁ = m₂
    · simp only [hm, ↓reduceIte, add_zero]
      simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte, map_zero, add_zero, zero_add,
        Complex.normSq_ofReal]
      ring
    · simp only [hm, ↓reduceIte, zero_add]
      have hterm : ∀ a b : Fin 2,
          Complex.normSq (((Y * Real.sqrt (βm m₁.1) * Real.sqrt (βm m₂.1) *
            (∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) : ℝ) : ℂ) *
            fourierCoeff v (m₁.1 - m₂.1)) =
          Y ^ 2 * βm m₁.1 * βm m₂.1 * Complex.normSq (fourierCoeff v (m₁.1 - m₂.1)) *
            (∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) ^ 2 := by
        intro a b
        rw [map_mul, Complex.normSq_ofReal]
        have h1 : Real.sqrt (βm m₁.1) ^ 2 = βm m₁.1 := Real.sq_sqrt (le_of_lt (hβ m₁.1 m₁.2))
        have h2 : Real.sqrt (βm m₂.1) ^ 2 = βm m₂.1 := Real.sq_sqrt (le_of_lt (hβ m₂.1 m₂.2))
        calc (Y * Real.sqrt (βm m₁.1) * Real.sqrt (βm m₂.1) *
                ∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) *
              (Y * Real.sqrt (βm m₁.1) * Real.sqrt (βm m₂.1) *
                ∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) *
              Complex.normSq (fourierCoeff v (m₁.1 - m₂.1))
            = Y ^ 2 * (Real.sqrt (βm m₁.1) ^ 2) * (Real.sqrt (βm m₂.1) ^ 2) *
                Complex.normSq (fourierCoeff v (m₁.1 - m₂.1)) *
                (∑ s : Fin 3, polBasisOf k hk hk0 m₁.1 a s * polBasisOf k hk hk0 m₂.1 b s) ^ 2 := by ring
          _ = _ := by rw [h1, h2]
      simp_rw [hterm, ← Finset.mul_sum, polBasisOf_trace k hk hk0 m₁.1 m₂.1]
      ring
  simp_rw [hsplit_inner, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_coe_sort M (fun m => 2 * (1 - βm m * A m) ^ 2)]
    refine Finset.sum_congr rfl fun m₁ _ => by simp
  · rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort M (fun m₁ => Y ^ 2 * ∑ m₂ ∈ M, _)]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort M]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    by_cases h : m₁ = m₂
    · simp [h]
    · have hval : m₁.1 ≠ m₂.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]

/-! ## 5. Reduced test momenta `kRed` and mode relabeling `mOf` -/

def mShift (k_cart : Fin 3 → ℝ) (σ : B3) : Mode :=
  fun i => ⌊T_inv (actR σ k_cart) i + 1 / 2⌋

def kRed (k_cart : Fin 3 → ℝ) (σ : B3) : Coordinates :=
  fun i => T_inv (actR σ k_cart) i - (mShift k_cart σ i : ℝ)

lemma kRed_mem_reciprocalCell (k_cart : Fin 3 → ℝ) (σ : B3) :
    kRed k_cart σ ∈ reciprocalCell := by
  constructor <;> intro i
  · have h1 : (mShift k_cart σ i : ℝ) ≤ T_inv (actR σ k_cart) i + 1 / 2 :=
      Int.floor_le _
    simp only [kRed]; linarith
  · have h2 : T_inv (actR σ k_cart) i + 1 / 2 < (mShift k_cart σ i : ℝ) + 1 :=
      Int.lt_floor_add_one _
    simp only [kRed]; linarith

lemma kRed_ne_zero_of_nonint {k_cart : Fin 3 → ℝ} (hnonint : ¬ ∀ i : Fin 3, ∃ n : ℤ, k_cart i = n)
    (σ : B3) : kRed k_cart σ ≠ 0 := by
  intro hz
  apply hnonint
  intro i
  set m0 : Mode := mShift k_cart σ
  have hq : T_inv (actR σ k_cart) = fun j => (m0 j : ℝ) := by
    ext j
    have hj : T_inv (actR σ k_cart) j - (m0 j : ℝ) = 0 := congrFun hz j
    linarith
  have hcart : actR σ k_cart = fun j => (T_int m0 j : ℝ) := by
    have := congrArg T_mat hq
    rw [T_mat_inv] at this
    rw [this]
    ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [T_mat, T_int]
  have horig : k_cart = fun j => (actZ (B3_inv σ) (T_int m0) j : ℝ) := by
    have := congrArg (actR (B3_inv σ)) hcart
    rw [actR_inv_left] at this
    rw [this]
    ext j; simp only [actR, actZ]; by_cases hs : (B3_inv σ).2 j = true <;> simp [hs]
  exact ⟨actZ (B3_inv σ) (T_int m0) i, congrFun horig i⟩

def mOf (k_cart : Fin 3 → ℝ) (σ : B3) (g : Mode) : Mode :=
  T_int_inv (actZ σ g) + mShift k_cart σ

lemma wavevecReal_mOf (k_cart : Fin 3 → ℝ) (σ : B3) {g : Mode} (hg : isEven g) :
    wavevecReal (kRed k_cart σ) (mOf k_cart σ g) = actR σ (fun i => k_cart i + (g i : ℝ)) := by
  ext i
  rw [wavevecReal_eq]
  have hTint_add : T_int (mOf k_cart σ g) i = actZ σ g i + T_int (mShift k_cart σ) i := by
    have hadd : ∀ a b : Mode, T_int (a + b) i = T_int a i + T_int b i := fun a b => by
      rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_int, Pi.add_apply] <;> ring
    rw [mOf, hadd, T_int_right_inv (actZ_isEven σ hg)]
  have hTmat_sub : T_mat (kRed k_cart σ) i = actR σ k_cart i - (T_int (mShift k_cart σ) i : ℝ) := by
    have hsub : T_mat (kRed k_cart σ) i =
        T_mat (T_inv (actR σ k_cart)) i - T_mat (fun j => (mShift k_cart σ j : ℝ)) i := by
      rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_mat, kRed] <;> ring
    rw [hsub, T_mat_inv]
    congr 1
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [T_mat, T_int]
  rw [hTint_add, hTmat_sub, actR_add_actZ]
  push_cast; ring

lemma waveSq_mOf (k_cart : Fin 3 → ℝ) (σ : B3) {g : Mode} (hg : isEven g) :
    waveSq (kRed k_cart σ) (mOf k_cart σ g) = ∑ i : Fin 3, (k_cart i + (g i : ℝ)) ^ 2 := by
  unfold waveSq
  simp_rw [wavevecReal_mOf k_cart σ hg]
  exact actR_sq σ _

lemma mOf_sub (k_cart : Fin 3 → ℝ) (σ : B3) {g₁ g₂ : Mode} (h1 : isEven g₁) (h2 : isEven g₂) :
    mOf k_cart σ g₁ - mOf k_cart σ g₂ = T_int_inv (actZ σ (g₁ - g₂)) := by
  have hev : isEven (actZ σ (g₁ - g₂)) := by
    refine actZ_isEven σ ?_
    simp only [isEven, Pi.sub_apply] at h1 h2 ⊢; omega
  have h1' := actZ_isEven σ h1
  have h2' := actZ_isEven σ h2
  have hTint_eq : T_int (mOf k_cart σ g₁ - mOf k_cart σ g₂) = T_int (T_int_inv (actZ σ (g₁ - g₂))) := by
    rw [T_int_right_inv hev, actZ_sub]
    have hsub_m : mOf k_cart σ g₁ - mOf k_cart σ g₂ =
        T_int_inv (actZ σ g₁) - T_int_inv (actZ σ g₂) := by
      simp only [mOf]; abel
    rw [hsub_m]
    ext i
    have hlin : T_int (T_int_inv (actZ σ g₁) - T_int_inv (actZ σ g₂)) i =
        T_int (T_int_inv (actZ σ g₁)) i - T_int (T_int_inv (actZ σ g₂)) i := by
      rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [T_int, Pi.sub_apply] <;> ring
    rw [hlin, T_int_right_inv h1', T_int_right_inv h2']
    rfl
  have := congrArg T_int_inv hTint_eq
  rwa [T_int_left_inv, T_int_left_inv] at this

lemma mOf_inj (k_cart : Fin 3 → ℝ) (σ : B3) {g₁ g₂ : Mode} (h1 : isEven g₁) (h2 : isEven g₂)
    (heq : mOf k_cart σ g₁ = mOf k_cart σ g₂) : g₁ = g₂ := by
  have hsub : mOf k_cart σ g₁ - mOf k_cart σ g₂ = 0 := sub_eq_zero.mpr heq
  rw [mOf_sub k_cart σ h1 h2] at hsub
  have hev : isEven (actZ σ (g₁ - g₂)) := by
    refine actZ_isEven σ ?_
    simp only [isEven, Pi.sub_apply] at h1 h2 ⊢; omega
  have h0 : actZ σ (g₁ - g₂) = 0 := by
    have := congrArg T_int hsub
    rw [T_int_right_inv hev] at this
    rw [this]; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [T_int]
  have hdiff : g₁ - g₂ = 0 := by
    have := congrArg (actZ (B3_inv σ)) h0
    rw [actZ_inv_left] at this
    rw [this]; ext i; simp [actZ]
  exact sub_eq_zero.mp hdiff

end

end PC001936.Operators

namespace PC001936.Main

open PC001936 PC001936.Proof PC001936.EmptyLattice PC001936.Spectral PC001936.Operators
open PC001936Cert MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## 1. Orbit-averaging machinery -/

lemma natTripleToMode_inj {a b : ℕ × ℕ × ℕ} (h : natTripleToMode a = natTripleToMode b) :
    a = b := by
  have h0 : (a.1 : ℤ) - 4 = (b.1 : ℤ) - 4 := congrFun h 0
  have h1 : (a.2.1 : ℤ) - 4 = (b.2.1 : ℤ) - 4 := congrFun h 1
  have h2 : (a.2.2 : ℤ) - 4 = (b.2.2 : ℤ) - 4 := congrFun h 2
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

lemma foldl_add_triple {α : Type*} (l : List α) (f : α → ℕ × ℕ × ℕ) (init : ℕ × ℕ × ℕ) :
    l.foldl (fun acc x => (acc.1 + (f x).1, acc.2.1 + (f x).2.1, acc.2.2 + (f x).2.2)) init =
      (init.1 + (l.map (fun x => (f x).1)).sum,
       init.2.1 + (l.map (fun x => (f x).2.1)).sum,
       init.2.2 + (l.map (fun x => (f x).2.2)).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

lemma ceilDiv_le (n d : ℕ) (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd_pos]
  have hnat : n ≤ ceilDiv n d * d := by
    unfold ceilDiv
    rw [Nat.mul_comm]
    have hmod := Nat.div_add_mod (n + d - 1) d
    have hlt := Nat.mod_lt (n + d - 1) hd
    omega
  exact_mod_cast hnat

lemma absDiffNat_cast_sq (a b : ℕ) :
    ((absDiffNat a b : ℝ)) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold absDiffNat
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · push Not at h; rw [Nat.cast_sub (le_of_lt h)]

lemma dotSqShifted_eq (a0 a1 a2 b0 b1 b2 C : ℕ) :
    (dotSqShifted a0 a1 a2 b0 b1 b2 C : ℝ) =
      (((a0 : ℝ) - C) * ((b0 : ℝ) - C) + ((a1 : ℝ) - C) * ((b1 : ℝ) - C) +
        ((a2 : ℝ) - C) * ((b2 : ℝ) - C)) ^ 2 := by
  unfold dotSqShifted
  set pos : ℕ := a0 * b0 + a1 * b1 + a2 * b2 + 3 * C * C
  set neg : ℕ := (a0 + b0 + a1 + b1 + a2 + b2) * C
  have hsq : ((absDiffNat pos neg * absDiffNat pos neg : ℕ) : ℝ) = ((pos : ℝ) - (neg : ℝ)) ^ 2 := by
    push_cast
    rw [← sq, absDiffNat_cast_sq]
  rw [hsq]
  simp only [pos, neg]
  push_cast
  ring

lemma sortAbsDiffNat_eq_sortAbsZ (g h : ℕ × ℕ × ℕ) :
    sortAbsDiffNat g h = sortAbsZ (natTripleToMode g - natTripleToMode h) := by
  have hcoord : ∀ a b : ℕ, (((a : ℤ) - 4) - ((b : ℤ) - 4)).natAbs = absDiffNat a b := by
    intro a b; unfold absDiffNat; split_ifs <;> omega
  unfold sortAbsDiffNat sortAbsZ
  simp only [Pi.sub_apply, natTripleToMode, hcoord]

lemma sortAbsZ_ofSortedNat {r : ℕ × ℕ × ℕ} (h1 : r.1 ≤ r.2.1) (h2 : r.2.1 ≤ r.2.2) :
    sortAbsZ (ofSortedNat r) = r := by
  unfold sortAbsZ ofSortedNat
  simp only [Int.natAbs_natCast]
  rw [sort3_eq]
  simp only [h1, h2, ↓reduceIte]

def orbFinset (rep : ℕ × ℕ × ℕ) : Finset Mode :=
  Finset.univ.image fun σ : B3 => T_int_inv (actZ σ (ofSortedNat rep))

lemma isEven_ofSortedNat {r : ℕ × ℕ × ℕ} (h : (r.1 + r.2.1 + r.2.2) % 2 = 0) :
    isEven (ofSortedNat r) := by
  simp only [isEven, ofSortedNat]
  omega

lemma mem_orbFinset_iff {rep : ℕ × ℕ × ℕ}
    (h1 : rep.1 ≤ rep.2.1) (h2 : rep.2.1 ≤ rep.2.2)
    (hev : (rep.1 + rep.2.1 + rep.2.2) % 2 = 0) (q : Mode) :
    q ∈ orbFinset rep ↔ sortAbsZ (T_int q) = rep := by
  have hre : isEven (ofSortedNat rep) := isEven_ofSortedNat hev
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨σ, _, rfl⟩
    rw [T_int_right_inv (actZ_isEven σ hre), sortAbsZ_actZ, sortAbsZ_ofSortedNat h1 h2]
  · intro hs
    obtain ⟨τ, hτ⟩ := exists_actZ_to_sorted (T_int q)
    rw [hs] at hτ
    refine Finset.mem_image.mpr ⟨B3_inv τ, Finset.mem_univ _, ?_⟩
    rw [← hτ, actZ_inv_left, T_int_left_inv]

lemma orbFinset_zero_not_mem {rep : ℕ × ℕ × ℕ}
    (h1 : rep.1 ≤ rep.2.1) (h2 : rep.2.1 ≤ rep.2.2)
    (hev : (rep.1 + rep.2.1 + rep.2.2) % 2 = 0) (hne : rep ≠ (0, 0, 0)) :
    (0 : Mode) ∉ orbFinset rep := by
  rw [mem_orbFinset_iff h1 h2 hev]
  have hT0 : T_int 0 = 0 := by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [T_int]
  rw [hT0]
  have hs0 : sortAbsZ 0 = (0, 0, 0) := by decide
  rw [hs0]
  exact hne.symm

lemma sum_B3_normSq_fourierCoeff (w : Coordinates → ℝ) (Δ : Mode) (hΔ : isEven Δ)
    {rep : ℕ × ℕ × ℕ} (h1 : rep.1 ≤ rep.2.1) (h2 : rep.2.1 ≤ rep.2.2)
    (hev : (rep.1 + rep.2.1 + rep.2.2) % 2 = 0) (hs : sortAbsZ Δ = rep) :
    ∑ σ : B3, Complex.normSq (fourierCoeff w (T_int_inv (actZ σ Δ))) =
      (stabCountSorted rep : ℝ) * ∑ q ∈ orbFinset rep, Complex.normSq (fourierCoeff w q) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset B3), T_int_inv (actZ σ Δ) ∈ orbFinset rep := by
    intro σ _
    rw [mem_orbFinset_iff h1 h2 hev, T_int_right_inv (actZ_isEven σ hΔ), sortAbsZ_actZ, hs]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hfiber_eq : (Finset.univ.filter fun σ : B3 => T_int_inv (actZ σ Δ) = q) =
      (Finset.univ.filter fun σ : B3 => actZ σ Δ = T_int q) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← h, T_int_right_inv (actZ_isEven σ hΔ)]
    · intro h; rw [h, T_int_left_inv]
  have hsort_q : sortAbsZ (T_int q) = rep := (mem_orbFinset_iff h1 h2 hev q).mp hq
  have hcard : (Finset.univ.filter fun σ : B3 => T_int_inv (actZ σ Δ) = q).card =
      stabCountSorted rep := by
    rw [hfiber_eq, card_fiber_eq_stab Δ (T_int q) (hs.trans hsort_q.symm), hsort_q]
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : B3 => T_int_inv (actZ σ Δ) = q),
      Complex.normSq (fourierCoeff w (T_int_inv (actZ σ Δ))) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : B3 => T_int_inv (actZ σ Δ) = q),
        Complex.normSq (fourierCoeff w q) :=
    Finset.sum_congr rfl fun σ hσ => by
      rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]

lemma checkOneOrbit_bound (modesNat : List (ℕ × ℕ × ℕ)) (hmodes_nd : modesNat.Nodup)
    (scaleK k0 k1 k2 C : ℕ) (hscale : 0 < scaleK) (hC : C = 4 * scaleK)
    (k_cart : Fin 3 → ℝ)
    (hk0 : k_cart 0 = (k0 : ℝ) / scaleK) (hk1 : k_cart 1 = (k1 : ℝ) / scaleK)
    (hk2 : k_cart 2 = (k2 : ℝ) / scaleK)
    (bTab : ℕ → ℕ × ℕ) (e0 e1 e2 : ℕ) (rep : ℕ × ℕ × ℕ)
    (hmodes_dpos : ∀ g ∈ modesNat,
      0 < absDiffNat (scaleK * g.1 + k0) C * absDiffNat (scaleK * g.1 + k0) C +
          absDiffNat (scaleK * g.2.1 + k1) C * absDiffNat (scaleK * g.2.1 + k1) C +
          absDiffNat (scaleK * g.2.2 + k2) C * absDiffNat (scaleK * g.2.2 + k2) C)
    (hok : checkOneOrbit modesNat scaleK k0 k1 k2 C bTab e0 e1 e2 rep = true)
    (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    let dScaled (g : ℕ × ℕ × ℕ) : ℕ :=
      absDiffNat (scaleK * g.1 + k0) C * absDiffNat (scaleK * g.1 + k0) C +
      absDiffNat (scaleK * g.2.1 + k1) C * absDiffNat (scaleK * g.2.1 + k1) C +
      absDiffNat (scaleK * g.2.2 + k2) C * absDiffNat (scaleK * g.2.2 + k2) C
    let βval (g : ℕ × ℕ × ℕ) : ℝ :=
      ((1 - f) * ((bTab (dScaled g)).1 : ℝ) + f * ((bTab (dScaled g)).2 : ℝ)) / 1000000
    ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
      (if g = h ∨ sortAbsDiffNat g h ≠ rep then (0 : ℝ)
       else ((stabCountSorted rep : ℝ) / 48) *
         (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
           ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
            (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
         (βval g * βval h)) ≤
    ((e0 : ℝ) / 1000000) * (1 - f) ^ 2 + ((e1 : ℝ) / 1000000) * (1 - f) * f +
      ((e2 : ℝ) / 1000000) * f ^ 2 := by
  intro dScaled βval
  let stepFn (g h : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    if g == h then (0, 0, 0)
    else if sortAbsDiffNat g h != rep then (0, 0, 0)
    else
      let a0 := scaleK * g.1 + k0
      let a1 := scaleK * g.2.1 + k1
      let a2 := scaleK * g.2.2 + k2
      let b0 := scaleK * h.1 + k0
      let b1 := scaleK * h.2.1 + k1
      let b2 := scaleK * h.2.2 + k2
      let d := dScaled g
      let e := dScaled h
      let numTr := d * e + dotSqShifted a0 a1 a2 b0 b1 b2 C
      let den := d * e * 48 * 1000000000000
      let (l1, r1) := bTab d
      let (l2, r2) := bTab e
      (ceilDiv (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den,
       ceilDiv (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den,
       ceilDiv (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den)
  have hfold_eq :
      (modesNat.foldl (fun (acc : ℕ × ℕ × ℕ) g =>
        modesNat.foldl (fun (acc : ℕ × ℕ × ℕ) h =>
          if g == h then acc
          else if sortAbsDiffNat g h != rep then acc
          else
            let a0 := scaleK * g.1 + k0
            let a1 := scaleK * g.2.1 + k1
            let a2 := scaleK * g.2.2 + k2
            let b0 := scaleK * h.1 + k0
            let b1 := scaleK * h.2.1 + k1
            let b2 := scaleK * h.2.2 + k2
            let d := absDiffNat a0 C * absDiffNat a0 C + absDiffNat a1 C * absDiffNat a1 C + absDiffNat a2 C * absDiffNat a2 C
            let e := absDiffNat b0 C * absDiffNat b0 C + absDiffNat b1 C * absDiffNat b1 C + absDiffNat b2 C * absDiffNat b2 C
            let numTr := d * e + dotSqShifted a0 a1 a2 b0 b1 b2 C
            let den := d * e * 48 * 1000000000000
            let (l1, r1) := bTab d
            let (l2, r2) := bTab e
            let c0 := ceilDiv (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den
            let c1 := ceilDiv (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den
            let c2 := ceilDiv (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den
            (acc.1 + c0, acc.2.1 + c1, acc.2.2 + c2)) acc) (0, 0, 0)) =
      (∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).1,
       ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.1,
       ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.2) := by
    have hinner : ∀ (g : ℕ × ℕ × ℕ) (acc : ℕ × ℕ × ℕ),
        modesNat.foldl (fun (acc : ℕ × ℕ × ℕ) h =>
          if g == h then acc
          else if sortAbsDiffNat g h != rep then acc
          else
            let a0 := scaleK * g.1 + k0
            let a1 := scaleK * g.2.1 + k1
            let a2 := scaleK * g.2.2 + k2
            let b0 := scaleK * h.1 + k0
            let b1 := scaleK * h.2.1 + k1
            let b2 := scaleK * h.2.2 + k2
            let d := absDiffNat a0 C * absDiffNat a0 C + absDiffNat a1 C * absDiffNat a1 C + absDiffNat a2 C * absDiffNat a2 C
            let e := absDiffNat b0 C * absDiffNat b0 C + absDiffNat b1 C * absDiffNat b1 C + absDiffNat b2 C * absDiffNat b2 C
            let numTr := d * e + dotSqShifted a0 a1 a2 b0 b1 b2 C
            let den := d * e * 48 * 1000000000000
            let (l1, r1) := bTab d
            let (l2, r2) := bTab e
            let c0 := ceilDiv (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den
            let c1 := ceilDiv (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den
            let c2 := ceilDiv (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den
            (acc.1 + c0, acc.2.1 + c1, acc.2.2 + c2)) acc =
        (acc.1 + (modesNat.map (fun h => (stepFn g h).1)).sum,
         acc.2.1 + (modesNat.map (fun h => (stepFn g h).2.1)).sum,
         acc.2.2 + (modesNat.map (fun h => (stepFn g h).2.2)).sum) := by
      intro g acc
      rw [← foldl_add_triple modesNat (stepFn g) acc]
      congr 1; funext a h
      simp only [stepFn, dScaled]
      by_cases hgh : (g == h) = true
      · simp [hgh]
      · simp only [hgh, Bool.false_eq_true, ↓reduceIte]
        by_cases hsr : (sortAbsDiffNat g h != rep) = true
        · simp [hsr]
        · simp [hsr]
    simp_rw [hinner]
    rw [foldl_add_triple modesNat (fun g =>
      ((modesNat.map (fun h => (stepFn g h).1)).sum,
       (modesNat.map (fun h => (stepFn g h).2.1)).sum,
       (modesNat.map (fun h => (stepFn g h).2.2)).sum)) (0, 0, 0)]
    simp only [zero_add]
    have hsum_eq : ∀ (F : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ),
        (modesNat.map (fun g => (modesNat.map (fun h => F g h)).sum)).sum =
        ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, F g h := by
      intro F
      rw [← List.sum_toFinset _ hmodes_nd]
      congr 1; ext g
      rw [← List.sum_toFinset _ hmodes_nd]
    exact Prod.ext (hsum_eq fun g h => (stepFn g h).1)
      (Prod.ext (hsum_eq fun g h => (stepFn g h).2.1) (hsum_eq fun g h => (stepFn g h).2.2))
  unfold checkOneOrbit at hok
  dsimp only at hok
  rw [hfold_eq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨he0, he1⟩, he2⟩
  have h1f : 0 ≤ 1 - f := by linarith
  have hscale_ne : (scaleK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hscale)
  have hpair : ∀ g ∈ modesNat.toFinset, ∀ h ∈ modesNat.toFinset,
      (if g = h ∨ sortAbsDiffNat g h ≠ rep then (0 : ℝ)
       else ((stabCountSorted rep : ℝ) / 48) *
         (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
           ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
            (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
         (βval g * βval h)) ≤
      (((stepFn g h).1 : ℝ) / 1000000) * (1 - f) ^ 2 +
      (((stepFn g h).2.1 : ℝ) / 1000000) * (1 - f) * f +
      (((stepFn g h).2.2 : ℝ) / 1000000) * f ^ 2 := by
    intro g hg h hh
    by_cases hcond : g = h ∨ sortAbsDiffNat g h ≠ rep
    · simp only [hcond, ↓reduceIte]; positivity
    · simp only [hcond, ↓reduceIte]
      push Not at hcond
      rcases hcond with ⟨hne, hrep⟩
      have hgh_b : (g == h) = false := beq_false_of_ne hne
      have hsr_b : (sortAbsDiffNat g h != rep) = false := by simp [hrep]
      have hg_mem : g ∈ modesNat := List.mem_toFinset.mp hg
      have hh_mem : h ∈ modesNat := List.mem_toFinset.mp hh
      have hd_pos : 0 < dScaled g := hmodes_dpos g hg_mem
      have he_pos : 0 < dScaled h := hmodes_dpos h hh_mem
      have hvec : ∀ p : ℕ × ℕ × ℕ,
          k_cart 0 + (natTripleToMode p 0 : ℝ) = (((scaleK * p.1 + k0 : ℕ) : ℝ) - C) / scaleK ∧
          k_cart 1 + (natTripleToMode p 1 : ℝ) = (((scaleK * p.2.1 + k1 : ℕ) : ℝ) - C) / scaleK ∧
          k_cart 2 + (natTripleToMode p 2 : ℝ) = (((scaleK * p.2.2 + k2 : ℕ) : ℝ) - C) / scaleK := by
        intro p
        refine ⟨?_, ?_, ?_⟩
        · rw [hk0]; simp only [natTripleToMode, hC]; push_cast; field_simp; ring
        · rw [hk1]; simp only [natTripleToMode, hC]; push_cast; field_simp; ring
        · rw [hk2]; simp only [natTripleToMode, hC]; push_cast; field_simp; ring
      have hsq_eq : ∀ p : ℕ × ℕ × ℕ,
          ∑ s : Fin 3, (k_cart s + (natTripleToMode p s : ℝ)) ^ 2 =
            (dScaled p : ℝ) / (scaleK : ℝ) ^ 2 := by
        intro p
        rw [Fin.sum_univ_three, (hvec p).1, (hvec p).2.1, (hvec p).2.2]
        simp only [dScaled]
        push_cast
        simp_rw [← sq, absDiffNat_cast_sq]
        field_simp
        push_cast
        ring
      have hdot_eq :
          (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
            (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 =
          (dotSqShifted (scaleK * g.1 + k0) (scaleK * g.2.1 + k1) (scaleK * g.2.2 + k2)
            (scaleK * h.1 + k0) (scaleK * h.2.1 + k1) (scaleK * h.2.2 + k2) C : ℝ) /
          (scaleK : ℝ) ^ 4 := by
        rw [Fin.sum_univ_three, (hvec g).1, (hvec g).2.1, (hvec g).2.2,
          (hvec h).1, (hvec h).2.1, (hvec h).2.2, dotSqShifted_eq]
        field_simp
      rw [hsq_eq g, hsq_eq h, hdot_eq]
      set d := dScaled g
      set e := dScaled h
      set numTr := d * e + dotSqShifted (scaleK * g.1 + k0) (scaleK * g.2.1 + k1)
        (scaleK * g.2.2 + k2) (scaleK * h.1 + k0) (scaleK * h.2.1 + k1)
        (scaleK * h.2.2 + k2) C
      set den := d * e * 48 * 1000000000000
      have hden_pos : 0 < den := by positivity
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have he_rpos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
      have htr_eq :
          1 + (dotSqShifted (scaleK * g.1 + k0) (scaleK * g.2.1 + k1) (scaleK * g.2.2 + k2)
                (scaleK * h.1 + k0) (scaleK * h.2.1 + k1) (scaleK * h.2.2 + k2) C : ℝ) /
              (scaleK : ℝ) ^ 4 / ((d : ℝ) / (scaleK : ℝ) ^ 2 * ((e : ℝ) / (scaleK : ℝ) ^ 2)) =
          (numTr : ℝ) / ((d : ℝ) * (e : ℝ)) := by
        simp only [numTr]; push_cast; field_simp
      rw [htr_eq]
      set l1 := (bTab d).1
      set r1 := (bTab d).2
      set l2 := (bTab e).1
      set r2 := (bTab e).2
      have hexp :
          ((stabCountSorted rep : ℝ) / 48) * ((numTr : ℝ) / ((d : ℝ) * (e : ℝ))) *
            (βval g * βval h) =
          (((stabCountSorted rep * numTr * (l1 * l2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            (1 - f) ^ 2 +
          (((stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            (1 - f) * f +
          (((stabCountSorted rep * numTr * (r1 * r2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            f ^ 2 := by
        simp only [βval, d, e, l1, r1, l2, r2, den]
        push_cast
        field_simp
        ring
      rw [hexp]
      have hstep : stepFn g h =
          (ceilDiv (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den,
           ceilDiv (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den,
           ceilDiv (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den) := by
        simp only [stepFn, hgh_b, hsr_b, Bool.false_eq_true, ↓reduceIte, d, e, numTr, den, l1, r1, l2, r2]
      rw [hstep]
      dsimp only
      have hc0 := ceilDiv_le (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den hden_pos
      have hc1 := ceilDiv_le (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den hden_pos
      have hc2 := ceilDiv_le (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den hden_pos
      have h1 : (((stabCountSorted rep * numTr * (l1 * l2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            (1 - f) ^ 2 ≤
          ((ceilDiv (stabCountSorted rep * numTr * (l1 * l2) * 1000000) den : ℝ) / 1000000) *
            (1 - f) ^ 2 := by gcongr
      have h2 : (((stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            (1 - f) * f ≤
          ((ceilDiv (stabCountSorted rep * numTr * (l1 * r2 + r1 * l2) * 1000000) den : ℝ) / 1000000) *
            (1 - f) * f := by gcongr
      have h3 : (((stabCountSorted rep * numTr * (r1 * r2) * 1000000 : ℕ) : ℝ) / (den : ℝ) / 1000000) *
            f ^ 2 ≤
          ((ceilDiv (stabCountSorted rep * numTr * (r1 * r2) * 1000000) den : ℝ) / 1000000) *
            f ^ 2 := by gcongr
      linarith
  calc ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, _
      ≤ ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
          ((((stepFn g h).1 : ℝ) / 1000000) * (1 - f) ^ 2 +
           (((stepFn g h).2.1 : ℝ) / 1000000) * (1 - f) * f +
           (((stepFn g h).2.2 : ℝ) / 1000000) * f ^ 2) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hpair g hg h hh
    _ = (((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).1 : ℕ) : ℝ) / 1000000) * (1 - f) ^ 2 +
        (((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.1 : ℕ) : ℝ) / 1000000) * (1 - f) * f +
        (((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.2 : ℕ) : ℝ) / 1000000) * f ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Nat.cast_sum]
    _ ≤ ((e0 : ℝ) / 1000000) * (1 - f) ^ 2 + ((e1 : ℝ) / 1000000) * (1 - f) * f +
        ((e2 : ℝ) / 1000000) * f ^ 2 := by
        have he0' : ((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).1 : ℕ) : ℝ) ≤ (e0 : ℝ) := by
          exact_mod_cast he0
        have he1' : ((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.1 : ℕ) : ℝ) ≤ (e1 : ℝ) := by
          exact_mod_cast he1
        have he2' : ((∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset, (stepFn g h).2.2 : ℕ) : ℝ) ≤ (e2 : ℝ) := by
          exact_mod_cast he2
        gcongr

lemma average_over_B3_le
    (modesNat reps : List (ℕ × ℕ × ℕ)) (hmodes_nd : modesNat.Nodup)
    (scaleK k0 k1 k2 C : ℕ) (hscale : 0 < scaleK) (hC : C = 4 * scaleK)
    (k_cart : Fin 3 → ℝ)
    (hk0 : k_cart 0 = (k0 : ℝ) / scaleK) (hk1 : k_cart 1 = (k1 : ℝ) / scaleK)
    (hk2 : k_cart 2 = (k2 : ℝ) / scaleK)
    (bTab : ℕ → ℕ × ℕ) (e0 e1 e2 : ℕ)
    (hmodes_even : ∀ g ∈ modesNat, (g.1 + g.2.1 + g.2.2) % 2 = 0)
    (hmodes_dpos : ∀ g ∈ modesNat,
      0 < absDiffNat (scaleK * g.1 + k0) C * absDiffNat (scaleK * g.1 + k0) C +
          absDiffNat (scaleK * g.2.1 + k1) C * absDiffNat (scaleK * g.2.1 + k1) C +
          absDiffNat (scaleK * g.2.2 + k2) C * absDiffNat (scaleK * g.2.2 + k2) C)
    (hreps_prop : ∀ r ∈ reps, r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2 ∧
      (r.1 + r.2.1 + r.2.2) % 2 = 0 ∧ r ≠ (0, 0, 0))
    (hall_reps : (modesNat.all fun g => modesNat.all fun h =>
      g == h || reps.contains (sortAbsDiffNat g h)) = true)
    (hreps_ok : (reps.all (checkOneOrbit modesNat scaleK k0 k1 k2 C bTab e0 e1 e2)) = true)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (f : ℝ) (hf_eq : f = ∫ x in unitCell, w x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    let dScaled (g : ℕ × ℕ × ℕ) : ℕ :=
      absDiffNat (scaleK * g.1 + k0) C * absDiffNat (scaleK * g.1 + k0) C +
      absDiffNat (scaleK * g.2.1 + k1) C * absDiffNat (scaleK * g.2.1 + k1) C +
      absDiffNat (scaleK * g.2.2 + k2) C * absDiffNat (scaleK * g.2.2 + k2) C
    let βval (g : ℕ × ℕ × ℕ) : ℝ :=
      ((1 - f) * ((bTab (dScaled g)).1 : ℝ) + f * ((bTab (dScaled g)).2 : ℝ)) / 1000000
    (1 / 48 : ℝ) * ∑ σ : B3, ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
      (if g = h then (0 : ℝ)
       else βval g * βval h *
         (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
           ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
            (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
         Complex.normSq (fourierCoeff w (mOf k_cart σ (natTripleToMode g) -
           mOf k_cart σ (natTripleToMode h)))) ≤
    f * (1 - f) * (((e0 : ℝ) / 1000000) * (1 - f) ^ 2 +
      ((e1 : ℝ) / 1000000) * (1 - f) * f + ((e2 : ℝ) / 1000000) * f ^ 2) := by
  intro dScaled βval
  set Tenv : ℝ := ((e0 : ℝ) / 1000000) * (1 - f) ^ 2 +
    ((e1 : ℝ) / 1000000) * (1 - f) * f + ((e2 : ℝ) / 1000000) * f ^ 2
  have heven_mode : ∀ g ∈ modesNat, isEven (natTripleToMode g) := by
    intro g hg; have := hmodes_even g hg; simp only [isEven, natTripleToMode]; omega
  have hswap :
      (1 / 48 : ℝ) * ∑ σ : B3, ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
        (if g = h then (0 : ℝ)
         else βval g * βval h *
           (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                  (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
             ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
              (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
           Complex.normSq (fourierCoeff w (mOf k_cart σ (natTripleToMode g) -
             mOf k_cart σ (natTripleToMode h)))) =
      ∑ r ∈ reps.toFinset,
        (∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
          if g = h ∨ sortAbsDiffNat g h ≠ r then (0 : ℝ)
          else ((stabCountSorted r : ℝ) / 48) *
            (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                   (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
              ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
               (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
            (βval g * βval h)) *
        (∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q)) := by
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext σ
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep1 : ∀ g ∈ modesNat.toFinset,
        ∑ σ : B3, (1 / 48 : ℝ) * ∑ h ∈ modesNat.toFinset,
          (if g = h then (0 : ℝ)
           else βval g * βval h *
             (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                    (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
               ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
                (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
             Complex.normSq (fourierCoeff w (mOf k_cart σ (natTripleToMode g) -
               mOf k_cart σ (natTripleToMode h)))) =
        ∑ h ∈ modesNat.toFinset, ∑ r ∈ reps.toFinset,
          (if g = h ∨ sortAbsDiffNat g h ≠ r then (0 : ℝ)
           else ((stabCountSorted r : ℝ) / 48) *
             (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                    (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
               ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
                (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
             (βval g * βval h)) *
          (∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q)) := by
      intro g hg
      conv_lhs =>
        arg 2; ext σ
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      by_cases hgh : g = h
      · simp [hgh]
      · simp only [hgh, ↓reduceIte, false_or]
        have hg_m := List.mem_toFinset.mp hg
        have hh_m := List.mem_toFinset.mp hh
        have hrep_in : sortAbsDiffNat g h ∈ reps.toFinset := by
          rw [List.mem_toFinset]
          have ha1 := (List.all_eq_true.mp hall_reps) g hg_m
          have ha2 := (List.all_eq_true.mp ha1) h hh_m
          simp only [Bool.or_eq_true, beq_iff_eq, hgh, false_or, List.contains_eq_mem,
            decide_eq_true_eq] at ha2
          exact ha2
        rw [Finset.sum_eq_single (sortAbsDiffNat g h)]
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          have hsub_eq : ∀ σ : B3,
              mOf k_cart σ (natTripleToMode g) - mOf k_cart σ (natTripleToMode h) =
              T_int_inv (actZ σ (natTripleToMode g - natTripleToMode h)) :=
            fun σ => mOf_sub k_cart σ (heven_mode g hg_m) (heven_mode h hh_m)
          simp_rw [hsub_eq]
          have hΔ_ev : isEven (natTripleToMode g - natTripleToMode h) := by
            have h1 := heven_mode g hg_m; have h2 := heven_mode h hh_m
            simp only [isEven, Pi.sub_apply] at h1 h2 ⊢; omega
          have hrp := hreps_prop (sortAbsDiffNat g h) (List.mem_toFinset.mp hrep_in)
          have hB3 := sum_B3_normSq_fourierCoeff w (natTripleToMode g - natTripleToMode h)
            hΔ_ev hrp.1 hrp.2.1 hrp.2.2.1 (sortAbsDiffNat_eq_sortAbsZ g h).symm
          have hfactor : ∀ σ : B3,
              (1 / 48 : ℝ) * (βval g * βval h *
                (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                       (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
                  ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
                   (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
                Complex.normSq (fourierCoeff w (T_int_inv (actZ σ (natTripleToMode g - natTripleToMode h))))) =
              ((1 / 48 : ℝ) * (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                       (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
                  ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
                   (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
                (βval g * βval h)) *
              Complex.normSq (fourierCoeff w (T_int_inv (actZ σ (natTripleToMode g - natTripleToMode h)))) := by
            intro σ; ring
          simp_rw [hfactor, ← Finset.mul_sum, hB3]
          ring
        · intro r _ hne
          rw [ite_eq_left_iff.mpr (fun h => absurd hne.symm h), zero_mul]
        · intro hn; exact absurd hrep_in hn
    rw [Finset.sum_congr rfl hstep1]
    symm
    trans ∑ r ∈ reps.toFinset, ∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
        (if g = h ∨ sortAbsDiffNat g h ≠ r then (0 : ℝ)
         else ((stabCountSorted r : ℝ) / 48) *
           (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                  (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
             ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
              (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
           (βval g * βval h)) *
        (∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q))
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_mul _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
  rw [hswap]
  have hle_env :
      ∑ r ∈ reps.toFinset,
        (∑ g ∈ modesNat.toFinset, ∑ h ∈ modesNat.toFinset,
          if g = h ∨ sortAbsDiffNat g h ≠ r then (0 : ℝ)
          else ((stabCountSorted r : ℝ) / 48) *
            (1 + (∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) *
                   (k_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
              ((∑ s : Fin 3, (k_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
               (∑ s : Fin 3, (k_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
            (βval g * βval h)) *
        (∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q)) ≤
      Tenv * ∑ r ∈ reps.toFinset, ∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hok_r := (List.all_eq_true.mp hreps_ok) r (List.mem_toFinset.mp hr)
    exact checkOneOrbit_bound modesNat hmodes_nd scaleK k0 k1 k2 C hscale hC k_cart hk0 hk1 hk2
      bTab e0 e1 e2 r hmodes_dpos hok_r f hf0 hf1
  have hdisj : (reps.toFinset : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint orbFinset := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (orbFinset r₁) (orbFinset r₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hp1 := hreps_prop r₁ (List.mem_toFinset.mp hr₁)
    have hp2 := hreps_prop r₂ (List.mem_toFinset.mp hr₂)
    have hs1 := (mem_orbFinset_iff hp1.1 hp1.2.1 hp1.2.2.1 q).mp hq1
    have hs2 := (mem_orbFinset_iff hp2.1 hp2.2.1 hp2.2.2.1 q).mp hq2
    exact hne (hs1.symm.trans hs2)
  set F_all : Finset Mode := reps.toFinset.biUnion orbFinset
  have hsum_biUnion :
      ∑ r ∈ reps.toFinset, ∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q) =
      ∑ q ∈ F_all, Complex.normSq (fourierCoeff w q) :=
    (Finset.sum_biUnion hdisj).symm
  have h0_not_mem : (0 : Mode) ∉ F_all := by
    intro h0
    rcases Finset.mem_biUnion.mp h0 with ⟨r, hr, h0r⟩
    have hp := hreps_prop r (List.mem_toFinset.mp hr)
    exact orbFinset_zero_not_mem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 h0r
  have hbessel : ∑ q ∈ F_all, Complex.normSq (fourierCoeff w q) ≤ f * (1 - f) := by
    have hb := finite_bessel_unitCell w hwm hw0 hw1 F_all h0_not_mem
    dsimp only at hb
    rwa [← hf_eq] at hb
  have hTenv_nn : 0 ≤ Tenv := by
    have : 0 ≤ 1 - f := by linarith
    positivity
  calc _ ≤ Tenv * ∑ r ∈ reps.toFinset, ∑ q ∈ orbFinset r, Complex.normSq (fourierCoeff w q) := hle_env
    _ = Tenv * ∑ q ∈ F_all, Complex.normSq (fourierCoeff w q) := by rw [hsum_biUnion]
    _ ≤ Tenv * (f * (1 - f)) := mul_le_mul_of_nonneg_left hbessel hTenv_nn
    _ = f * (1 - f) * Tenv := by ring

/-! ## 2. Mode-space subspace, scaled curl, and abstract-Finset resolvent reductions -/

lemma finrank_modeSpace (M : Finset Mode) :
    Module.finrank ℂ (ModeSpace M) = 2 * M.card := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

def keepIdxSet {M_all : Finset Mode} (M_keep : Finset Mode) : Finset (ModeIdx M_all) :=
  Finset.univ.filter fun idx => idx.1.1 ∈ M_keep

def embedKeepEquiv {M_all M_keep : Finset Mode} (hsub : M_keep ⊆ M_all) :
    EuclideanSpace ℂ {idx : ModeIdx M_all // idx ∈ keepIdxSet M_keep} ≃ₗ[ℂ] ModeSpace M_keep where
  toFun y := WithLp.toLp 2 fun idx =>
    y.ofLp ⟨(⟨idx.1.1, hsub idx.1.2⟩, idx.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.1.2⟩⟩
  invFun z := WithLp.toLp 2 fun idx =>
    z.ofLp (⟨idx.1.1.1, (Finset.mem_filter.mp idx.2).2⟩, idx.1.2)
  map_add' y₁ y₂ := by ext idx; rfl
  map_smul' c y := by ext idx; rfl
  left_inv y := by ext idx; rfl
  right_inv z := by ext idx; rfl

lemma embedKeepEquiv_multOp_eq {M_all M_keep : Finset Mode} (hsub : M_keep ⊆ M_all)
    (v : Coordinates → ℝ) (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (y : EuclideanSpace ℂ {idx : ModeIdx M_all // idx ∈ keepIdxSet M_keep}) :
    (⟪embedFinset (keepIdxSet M_keep) y,
      multOp v k hk hk0 M_all (embedFinset (keepIdxSet M_keep) y)⟫_ℂ).re =
    (⟪embedKeepEquiv hsub y, multOp v k hk hk0 M_keep (embedKeepEquiv hsub y)⟫_ℂ).re := by
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, multOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (Finset.subset_univ (keepIdxSet M_keep)) (fun i _ hi => by
    simp [embedFinset_apply, hi])]
  have hinner : ∀ i ∈ keepIdxSet M_keep,
      (∑ j : ModeIdx M_all,
        ((∑ r : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 r *
            polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
          fourierCoeff v (i.1.1 - j.1.1) * (embedFinset (keepIdxSet M_keep) y).ofLp j) *
        starRingEnd ℂ ((embedFinset (keepIdxSet M_keep) y).ofLp i) =
      (∑ j ∈ keepIdxSet M_keep,
        ((∑ r : Fin 3, polBasisOf k hk hk0 i.1.1 i.2 r *
            polBasisOf k hk hk0 j.1.1 j.2 r : ℝ) : ℂ) *
          fourierCoeff v (i.1.1 - j.1.1) * (embedFinset (keepIdxSet M_keep) y).ofLp j) *
        starRingEnd ℂ ((embedFinset (keepIdxSet M_keep) y).ofLp i) := by
    intro i _
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ (keepIdxSet M_keep)) (fun j _ hj => by
      simp [embedFinset_apply, hj])).symm
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_bij (fun i hi => (⟨i.1.1, (Finset.mem_filter.mp hi).2⟩, i.2)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.1.1 = i₂.1.1 := congrArg (fun p : ModeIdx M_keep => p.1.1) heq
    have h2 : i₁.2 = i₂.2 := congrArg (fun p : ModeIdx M_keep => p.2) heq
    exact Prod.ext (Subtype.ext h1) h2
  · intro j _
    exact ⟨(⟨j.1.1, hsub j.1.2⟩, j.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2⟩, rfl⟩
  · intro i hi
    simp only [embedFinset_apply, hi, ↓reduceDIte]
    have hstar : (embedKeepEquiv hsub y).ofLp (⟨i.1.1, (Finset.mem_filter.mp hi).2⟩, i.2) =
        y.ofLp ⟨i, hi⟩ := rfl
    rw [hstar]
    congr 1
    refine Finset.sum_bij (fun j hj => (⟨j.1.1, (Finset.mem_filter.mp hj).2⟩, j.2)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      exact Prod.ext (Subtype.ext (congrArg (fun p : ModeIdx M_keep => p.1.1) heq))
        (congrArg (fun p : ModeIdx M_keep => p.2) heq)
    · intro j _
      exact ⟨(⟨j.1.1, hsub j.1.2⟩, j.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2⟩, rfl⟩
    · intro j hj
      simp only [hj, ↓reduceDIte]; rfl

lemma embedKeepEquiv_diag_sum {M_all M_keep : Finset Mode} (hsub : M_keep ⊆ M_all)
    (A : Mode → ℝ) (y : EuclideanSpace ℂ {idx : ModeIdx M_all // idx ∈ keepIdxSet M_keep}) :
    ∑ i : {idx : ModeIdx M_all // idx ∈ keepIdxSet M_keep}, A i.1.1.1 * ‖y.ofLp i‖ ^ 2 =
    ∑ idx : ModeIdx M_keep, A idx.1.1 * ‖(embedKeepEquiv hsub y).ofLp idx‖ ^ 2 := by
  refine Fintype.sum_equiv
    { toFun := fun i => (⟨i.1.1.1, (Finset.mem_filter.mp i.2).2⟩, i.1.2)
      invFun := fun idx => ⟨(⟨idx.1.1, hsub idx.1.2⟩, idx.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

lemma cross_dot_self_zero (v : Amplitude) (a : Amplitude) :
    ∑ i : Fin 3, v i * crossProduct v a i = 0 := by
  simp only [Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

def scaledCurlField (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (sc : Mode → ℝ) : ModeSpace M →ₗ[ℂ] supportedOn k M where
  toFun x :=
    ⟨∑ m : M, Finsupp.single m.1 (((sc m.1 : ℝ) : ℂ) •
      crossProduct (wavevector k m.1) ((modeEquiv k hk hk0 M x).1 m.1)),
      by
        refine ⟨(mem_transverse_iff k _).mpr fun n => ?_, fun n hn => ?_⟩
        · rw [Finsupp.finsetSum_apply]
          by_cases hnm : n ∈ M
          · have hval : (∑ m : M, (Finsupp.single m.1 (((sc m.1 : ℝ) : ℂ) •
                crossProduct (wavevector k m.1) ((modeEquiv k hk hk0 M x).1 m.1))) n) =
                ((sc n : ℝ) : ℂ) • crossProduct (wavevector k n) ((modeEquiv k hk hk0 M x).1 n) := by
              rw [Finset.sum_eq_single ⟨n, hnm⟩]
              · simp
              · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hval]
            have hpull : ∑ i : Fin 3, wavevector k n i *
                (((sc n : ℝ) : ℂ) • crossProduct (wavevector k n) ((modeEquiv k hk hk0 M x).1 n)) i =
                ((sc n : ℝ) : ℂ) * ∑ i : Fin 3,
                  wavevector k n i * crossProduct (wavevector k n) ((modeEquiv k hk hk0 M x).1 n) i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
            rw [hpull, cross_dot_self_zero, mul_zero]
          · have hval : (∑ m : M, (Finsupp.single m.1 (((sc m.1 : ℝ) : ℂ) •
                crossProduct (wavevector k m.1) ((modeEquiv k hk hk0 M x).1 m.1))) n) = 0 :=
              Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hnm (h ▸ b.2))
            rw [hval]; simp
        · rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hn (h ▸ b.2))⟩
  map_add' x y := by
    ext n r
    simp only [Submodule.coe_add, Finsupp.add_apply, Pi.add_apply,
      Finsupp.finsetSum_apply, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmn : m.1 = n
    · subst hmn
      simp only [Finsupp.single_eq_same, map_add, Submodule.coe_add, Finsupp.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), Finsupp.single_eq_of_ne (Ne.symm hmn),
        Finsupp.single_eq_of_ne (Ne.symm hmn)]
      simp
  map_smul' c x := by
    ext n r
    simp only [SetLike.val_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.finsetSum_apply, Finset.sum_apply, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmn : m.1 = n
    · subst hmn
      simp only [Finsupp.single_eq_same, map_smul, SetLike.val_smul, Finsupp.smul_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), Finsupp.single_eq_of_ne (Ne.symm hmn)]
      simp

def scaledCurlOp (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (sc : Mode → ℝ) : ModeSpace M →ₗ[ℂ] ModeSpace M :=
  (modeEquiv k hk hk0 M).symm.toLinearMap.comp (scaledCurlField k hk hk0 M sc)

lemma scaledCurlOp_apply_mode (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (sc : Mode → ℝ) (x : ModeSpace M) {m : Mode} (hm : m ∈ M) :
    (modeEquiv k hk hk0 M (scaledCurlOp k hk hk0 M sc x)).1 m =
      ((sc m : ℝ) : ℂ) • crossProduct (wavevector k m) ((modeEquiv k hk hk0 M x).1 m) := by
  have h1 : modeEquiv k hk hk0 M (scaledCurlOp k hk hk0 M sc x) = scaledCurlField k hk hk0 M sc x :=
    (modeEquiv k hk hk0 M).apply_symm_apply _
  rw [h1]
  change (∑ m' : M, Finsupp.single m'.1 (((sc m'.1 : ℝ) : ℂ) •
      crossProduct (wavevector k m'.1) ((modeEquiv k hk hk0 M x).1 m'.1))) m = _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb; exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma scaledCurlOp_mode_normSq (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M : Finset Mode) (sc : Mode → ℝ) (x : ModeSpace M) (m : M) :
    ∑ a : Fin 2, ‖(scaledCurlOp k hk hk0 M sc x).ofLp (m, a)‖ ^ 2 =
      (sc m.1) ^ 2 * waveSq k m.1 * normSquared ((modeEquiv k hk hk0 M x).1 m.1) := by
  rw [← modeEquiv_normSq_at_mode k hk hk0 M (scaledCurlOp k hk hk0 M sc x) m,
      scaledCurlOp_apply_mode k hk hk0 M sc x m.2]
  have hns : ∀ (r : ℝ) (v : Amplitude), normSquared ((r : ℂ) • v) = r ^ 2 * normSquared v := by
    intro r v; unfold normSquared; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Complex.normSq_ofReal, sq]
  rw [hns, normSquared_crossProduct_of_transverse k _ (modeEquiv k hk hk0 M x).2.1 m.1]
  ring

lemma lower_subspace_electric
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hε_eq : ∀ᵐ x ∂volume.restrict unitCell, ε x = 1 + (4 / 25 : ℝ) * w x)
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M_skip M_keep : Finset Mode) (hMskip_card : M_skip.card = 65)
    (hdisj_SK : Disjoint M_skip M_keep)
    (hnotS_ge : ∀ m, m ∉ M_skip → (1757 / 169 : ℝ) ≤ waveSq k m)
    (hnotSK_ge : ∀ m, m ∉ M_skip → m ∉ M_keep → (2537 / 169 : ℝ) ≤ waveSq k m)
    (hK_lt : ∀ m ∈ M_keep, waveSq k m < 2537 / 169)
    (z' : ℝ) (hz'_pos : 0 < z') (hz'_lt1 : z' < 1757 / 169)
    (hminMax : minMax ε k 136 < z') :
    ∃ U : Submodule ℂ (ModeSpace M_keep),
      6 ≤ Module.finrank ℂ U ∧
      ∀ y ∈ U,
        ∑ idx : ModeIdx M_keep,
          (((2537 / 169 : ℝ) - (29 / 25) * z') * (waveSq k idx.1.1 - z') /
            ((4 / 25) * z' * ((2537 / 169 : ℝ) - waveSq k idx.1.1))) * ‖y.ofLp idx‖ ^ 2 ≤
          (⟪y, multOp w k hk hk0 M_keep y⟫_ℂ).re := by
  obtain ⟨a, ⟨S, hS_tr, hS_fin, hS_dim, rfl⟩, ha_lt⟩ :=
    exists_lt_of_csInf_lt (minMax_set_nonempty ε k 136) hminMax
  have : Module.Finite ℂ S := hS_fin
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  have hS_ray : ∀ h ∈ S,
      ∫ pt in unitCell, (ε pt)⁻¹ * normSquared (blochCurl k h pt) ≤
        z' * h.sum (fun _ a => normSquared a) := by
    intro h hhS
    by_cases hh0 : h = 0
    · subst hh0; simp [blochCurl, normSquared]
    · have hbdd := rayleigh_bddAbove_of_finite hε k S hS_tr
      have hle : rayleigh ε k h ≤ z' :=
        (le_csSup hbdd ⟨h, ⟨hhS, hh0⟩, rfl⟩).trans (le_of_lt ha_lt)
      have hpos := fourierField_normSq_pos hh0
      unfold rayleigh at hle
      rwa [div_le_iff₀ hpos] at hle
  obtain ⟨bS⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ S)) ℂ S) := ⟨Module.finBasis ℂ S⟩
  set M_S : Finset Mode := Finset.univ.biUnion fun i => (bS i : FourierField).support
  set M_big : Finset Mode := M_S ∪ M_skip ∪ M_keep
  set M_all : Finset Mode := M_big \ M_skip
  have hsub_skip : M_skip ⊆ M_big := Finset.subset_union_right.trans Finset.subset_union_left
  have hsub_keep : M_keep ⊆ M_all := Finset.subset_sdiff.mpr ⟨Finset.subset_union_right, hdisj_SK.symm⟩
  have hsub_all : M_all ⊆ M_big := Finset.sdiff_subset
  have hS_supp : ∀ h ∈ S, h ∈ supportedOn k M_big := by
    intro h hhS
    refine ⟨hS_tr hhS, fun m hm => ?_⟩
    by_contra hne
    have hrep := bS.sum_repr ⟨h, hhS⟩
    have hval : h = ∑ i, bS.repr ⟨h, hhS⟩ i • (bS i : FourierField) := by
      have := congrArg Subtype.val hrep
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
    rw [hval, Finsupp.finsetSum_apply] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.smul_apply] at hi
    have hbm : (bS i : FourierField) m ≠ 0 := fun hz => hi (by simp [hz])
    have hmMS : m ∈ M_S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hbm⟩
    exact hm (Finset.mem_union_left _ (Finset.mem_union_left _ hmMS))
  let vS : Fin (Module.finrank ℂ S) → ModeSpace M_big :=
    fun i => (modeEquiv k hk hk0 M_big).symm ⟨(bS i).1, hS_supp (bS i).1 (bS i).2⟩
  have hvS_li : LinearIndependent ℂ vS := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have h0 : (modeEquiv k hk hk0 M_big (∑ i, c i • vS i)).1 = 0 := by rw [hc, map_zero]; rfl
    have hsum_val : (modeEquiv k hk hk0 M_big (∑ i, c i • vS i)).1 = (∑ i, c i • bS i : S).1 := by
      rw [map_sum]
      simp only [map_smul, vS, LinearEquiv.apply_symm_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul]
    have hS0 : (∑ i, c i • bS i : S) = 0 := Subtype.ext (hsum_val.symm.trans h0)
    have h1 : bS.equivFun (bS.equivFun.symm c) = 0 := by
      have : bS.equivFun.symm c = ∑ i, c i • bS i := by simp
      rw [this, hS0, map_zero]
    rw [bS.equivFun.apply_symm_apply] at h1
    exact congrFun h1 i₀
  let S_big : Submodule ℂ (ModeSpace M_big) := Submodule.span ℂ (Set.range vS)
  have hSbig_dim : Module.finrank ℂ S_big = 136 := by
    rw [finrank_span_eq_card hvS_li, Fintype.card_fin, hS_dim]
  have hSbig_mem : ∀ x ∈ S_big, (modeEquiv k hk hk0 M_big x).1 ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      simp only [vS, LinearEquiv.apply_symm_apply]
      exact (bS i).2
    · simp [map_zero, S.zero_mem]
    · intro x y _ _ hxS hyS
      rw [map_add]; exact S.add_mem hxS hyS
    · intro a x _ hxS
      rw [map_smul]; exact S.smul_mem a hxS
  let projSkip : ModeSpace M_big →ₗ[ℂ] ModeSpace M_skip :=
    { toFun := fun x => WithLp.toLp 2 fun idx => x.ofLp (⟨idx.1.1, hsub_skip idx.1.2⟩, idx.2)
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  let S_ker : Submodule ℂ (ModeSpace M_big) := S_big ⊓ LinearMap.ker projSkip
  have hSker_dim : 6 ≤ Module.finrank ℂ S_ker := by
    have hrk := LinearMap.finrank_range_add_finrank_ker projSkip
    have hrg : Module.finrank ℂ (LinearMap.range projSkip) ≤ 130 := by
      calc Module.finrank ℂ (LinearMap.range projSkip)
          ≤ Module.finrank ℂ (ModeSpace M_skip) := Submodule.finrank_le _
        _ = 2 * M_skip.card := finrank_modeSpace M_skip
        _ = 130 := by rw [hMskip_card]
    have hsup : Module.finrank ℂ ↥(S_big ⊔ LinearMap.ker projSkip) ≤ 2 * M_big.card := by
      calc Module.finrank ℂ ↥(S_big ⊔ LinearMap.ker projSkip)
          ≤ Module.finrank ℂ (ModeSpace M_big) := Submodule.finrank_le _
        _ = 2 * M_big.card := finrank_modeSpace M_big
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S_big (LinearMap.ker projSkip)
    rw [finrank_modeSpace M_big] at hrk
    rw [hSbig_dim] at hgrass
    change 6 ≤ Module.finrank ℂ ↥(S_big ⊓ LinearMap.ker projSkip)
    omega
  let restrictAll : ModeSpace M_big →ₗ[ℂ] ModeSpace M_all :=
    { toFun := fun x => WithLp.toLp 2 fun idx => x.ofLp (⟨idx.1.1, hsub_all idx.1.2⟩, idx.2)
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  have hrest_inj : Function.Injective (restrictAll.domRestrict S_ker) := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext; ext ⟨m, a⟩
    by_cases hm : m.1 ∈ M_skip
    · have h1 := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx₁.2)) (⟨m.1, hm⟩, a)
      have h2 := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx₂.2)) (⟨m.1, hm⟩, a)
      simpa [projSkip] using h1.trans h2.symm
    · have hmA : m.1 ∈ M_all := Finset.mem_sdiff.mpr ⟨m.2, hm⟩
      exact congrFun (congrArg WithLp.ofLp heq) (⟨m.1, hmA⟩, a)
  let S₀ : Submodule ℂ (ModeSpace M_all) := S_ker.map restrictAll
  have hS0_dim : 6 ≤ Module.finrank ℂ S₀ := by
    rw [finrank_map_of_injective restrictAll S_ker hrest_inj]; exact hSker_dim
  have hS0_ray : ∀ x ∈ S₀,
      ∫ pt in unitCell, (ε pt)⁻¹ * normSquared (blochCurl k (modeEquiv k hk hk0 M_all x).1 pt) ≤
        z' * ‖x‖ ^ 2 := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨xb, hxb, rfl⟩
    have hmeq : (modeEquiv k hk hk0 M_all (restrictAll xb)).1 = (modeEquiv k hk hk0 M_big xb).1 := by
      ext m r
      by_cases hmA : m ∈ M_all
      · have hmB : m ∈ M_big := hsub_all hmA
        rw [modeEquiv_apply_mem k hk hk0 M_all (restrictAll xb) ⟨m, hmA⟩ r,
            modeEquiv_apply_mem k hk hk0 M_big xb ⟨m, hmB⟩ r]
        rfl
      · rw [(modeEquiv k hk hk0 M_all (restrictAll xb)).2.2 m hmA]
        by_cases hmB : m ∈ M_big
        · have hmS : m ∈ M_skip := by
            by_contra hns; exact hmA (Finset.mem_sdiff.mpr ⟨hmB, hns⟩)
          rw [modeEquiv_apply_mem k hk hk0 M_big xb ⟨m, hmB⟩ r]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          have h0 := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hxb.2)) (⟨m, hmS⟩, a)
          have : xb.ofLp (⟨m, hmB⟩, a) = 0 := by simpa [projSkip] using h0
          simp [this]
        · rw [(modeEquiv k hk hk0 M_big xb).2.2 m hmB]
    have hnorm_eq : (modeEquiv k hk hk0 M_all (restrictAll xb)).1.sum (fun _ a => normSquared a) =
        ‖restrictAll xb‖ ^ 2 := modeEquiv_normSq k hk hk0 M_all (restrictAll xb)
    rw [← hnorm_eq, hmeq]
    exact hS_ray _ (hSbig_mem xb hxb.1)
  have hall_d_ge : ∀ m ∈ M_all, (1757 / 169 : ℝ) ≤ waveSq k m := fun m hm =>
    hnotS_ge m (Finset.mem_sdiff.mp hm).2
  have hall_d_pos : ∀ m ∈ M_all, 0 < waveSq k m := fun m hm => by linarith [hall_d_ge m hm]
  let Φ_ME : ModeSpace M_all →ₗ[ℂ] ModeSpace M_all :=
    scaledCurlOp k hk hk0 M_all (fun m => (waveSq k m)⁻¹)
  have hΦ_diag : ∀ x : ModeSpace M_all,
      ∑ idx : ModeIdx M_all, waveSq k idx.1.1 * ‖(Φ_ME x).ofLp idx‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    have hterm : ∀ m : M_all,
        ∑ a : Fin 2, waveSq k m.1 * ‖(Φ_ME x).ofLp (m, a)‖ ^ 2 =
          normSquared ((modeEquiv k hk hk0 M_all x).1 m.1) := by
      intro m
      rw [← Finset.mul_sum, scaledCurlOp_mode_normSq k hk hk0 M_all _ x m]
      have hdp : waveSq k m.1 ≠ 0 := ne_of_gt (hall_d_pos m.1 m.2)
      field_simp
    simp_rw [hterm, modeEquiv_normSq_at_mode]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hΦ_inj : Function.Injective Φ_ME := by
    intro x₁ x₂ heq
    have hdiff : Φ_ME (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    have h0 : ‖x₁ - x₂‖ ^ 2 = 0 := by rw [← hΦ_diag (x₁ - x₂), hdiff]; simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let S_E : Submodule ℂ (ModeSpace M_all) := S₀.map Φ_ME
  have hSE_dim : 6 ≤ Module.finrank ℂ S_E := by
    rw [finrank_map_of_injective Φ_ME S₀ (fun a b h => Subtype.ext (hΦ_inj h))]; exact hS0_dim
  have hSE_ineq : ∀ y ∈ S_E,
      ∑ idx : ModeIdx M_all, waveSq k idx.1.1 * ‖y.ofLp idx‖ ^ 2 ≤
        z' * (‖y‖ ^ 2 + (4 / 25 : ℝ) * (⟪y, multOp w k hk hk0 M_all y⟫_ℂ).re) := by
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hxS0, rfl⟩
    set h := (modeEquiv k hk hk0 M_all x).1
    set C : Coordinates → Amplitude := blochCurl k h
    set E : Coordinates → Amplitude :=
      fun pt => ∑ m ∈ M_all, planeWave m pt • (modeEquiv k hk hk0 M_all (Φ_ME x)).1 m
    have hC_eq : ∀ pt, C pt =
        ∑ m ∈ M_all, planeWave m pt • crossProduct (wavevector k m) (h m) := by
      intro pt; unfold C blochCurl
      have hsupp : h.support ⊆ M_all := fun m hm => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M_all x).2.2 m hnot)
      exact Finset.sum_subset hsupp fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm]; simp
    have hE_amp : ∀ m ∈ M_all, (modeEquiv k hk hk0 M_all (Φ_ME x)).1 m =
        (((waveSq k m)⁻¹ : ℝ) : ℂ) • crossProduct (wavevector k m) (h m) := fun m hm =>
      scaledCurlOp_apply_mode k hk hk0 M_all (fun m => (waveSq k m)⁻¹) x hm
    have hCE_int : ∫ pt in unitCell, (∑ r : Fin 3, (C pt r * starRingEnd ℂ (E pt r)).re) = ‖x‖ ^ 2 := by
      have hexp : ∀ pt, ∑ r : Fin 3, (C pt r * starRingEnd ℂ (E pt r)).re =
          (∑ m ∈ M_all, ∑ n ∈ M_all,
            ((∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
              starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
              (planeWave m pt * starRingEnd ℂ (planeWave n pt)))).re := by
        intro pt
        rw [← Complex.re_sum]
        congr 1
        simp_rw [hC_eq pt, E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hexp]
      have hcont_t : ∀ m ∈ M_all, ∀ n ∈ M_all, Continuous (fun pt =>
          (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
            starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
            (planeWave m pt * starRingEnd ℂ (planeWave n pt))) := by
        intro m _ n _
        have hc1 := continuous_planeWave m; have hc2 := continuous_planeWave n; fun_prop
      have hint_all : IntegrableOn (fun pt => ∑ m ∈ M_all, ∑ n ∈ M_all,
          (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
            starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
            (planeWave m pt * starRingEnd ℂ (planeWave n pt))) unitCell :=
        integrable_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn =>
          integrableOn_continuous (hcont_t m hm n hn)
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all
      change (∫ pt in unitCell, (∑ m ∈ M_all, ∑ n ∈ M_all,
          (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
            starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
            (planeWave m pt * starRingEnd ℂ (planeWave n pt))).re) =
        (∫ pt in unitCell, ∑ m ∈ M_all, ∑ n ∈ M_all,
          (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
            starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
            (planeWave m pt * starRingEnd ℂ (planeWave n pt))).re at hcomm
      rw [hcomm]
      rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn =>
          integrableOn_continuous (hcont_t m hm n hn)]
      have hstep : ∀ m ∈ M_all,
          ∫ pt in unitCell, ∑ n ∈ M_all,
            (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
              starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
              (planeWave m pt * starRingEnd ℂ (planeWave n pt)) =
          ((normSquared (h m) : ℝ) : ℂ) := by
        intro m hm
        rw [integral_finsetSum _ fun n hn => integrableOn_continuous (hcont_t m hm n hn)]
        have hterm : ∀ n ∈ M_all,
            ∫ pt in unitCell,
              (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
                starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
                (planeWave m pt * starRingEnd ℂ (planeWave n pt)) =
            (∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
              starRingEnd ℂ ((modeEquiv k hk hk0 M_all (Φ_ME x)).1 n r)) *
              (if m = n then 1 else 0) := by
          intro n _; rw [integral_const_mul, integral_planeWave_mul_conj]
        rw [Finset.sum_congr rfl hterm]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, ↓reduceIte, hE_amp m hm,
          Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
        have hpull : ∑ r : Fin 3, crossProduct (wavevector k m) (h m) r *
              ((((waveSq k m)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (crossProduct (wavevector k m) (h m) r)) =
            (((waveSq k m)⁻¹ : ℝ) : ℂ) * ((normSquared (crossProduct (wavevector k m) (h m)) : ℝ) : ℂ) := by
          unfold normSquared; push_cast [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_left_comm, Complex.mul_conj]
        rw [hpull, normSquared_crossProduct_of_transverse k h (modeEquiv k hk hk0 M_all x).2.1 m]
        rw [← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hall_d_pos m hm)), one_mul]
      rw [Finset.sum_congr rfl hstep, ← Complex.ofReal_sum, Complex.ofReal_re]
      rw [← modeEquiv_normSq k hk hk0 M_all x]
      have hsupp : h.support ⊆ M_all := fun m hm => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M_all x).2.2 m hnot)
      exact (Finset.sum_subset hsupp fun m _ hm => by
        rw [Finsupp.notMem_support_iff.mp hm]; simp [normSquared]).symm
    have hcont_E : Continuous (fun pt => normSquared (E pt)) := by
      unfold normSquared
      refine continuous_finsetSum _ fun r _ => Complex.continuous_normSq.comp ?_
      have : (fun pt => E pt r) = fun pt => ∑ m ∈ M_all, planeWave m pt * (modeEquiv k hk hk0 M_all (Φ_ME x)).1 m r := by
        ext pt; simp [E, Finset.sum_apply]
      rw [this]; exact continuous_finsetSum _ fun m _ => (continuous_planeWave m).mul continuous_const
    have hcont_CE : Continuous (fun pt => 2 * ∑ r : Fin 3, (C pt r * starRingEnd ℂ (E pt r)).re) := by
      refine continuous_const.mul (continuous_finsetSum _ fun r _ => Complex.continuous_re.comp ?_)
      have h1 : Continuous (fun pt => C pt r) := (continuous_apply r).comp (continuous_blochCurl k h)
      have h2 : Continuous (fun pt => starRingEnd ℂ (E pt r)) := by
        refine Complex.continuous_conj.comp ?_
        have : (fun pt => E pt r) = fun pt => ∑ m ∈ M_all, planeWave m pt * (modeEquiv k hk hk0 M_all (Φ_ME x)).1 m r := by
          ext pt; simp [E, Finset.sum_apply]
        rw [this]; exact continuous_finsetSum _ fun m _ => (continuous_planeWave m).mul continuous_const
      exact h1.mul h2
    have hint_lhs : IntegrableOn (fun pt => 2 * ∑ r : Fin 3, (C pt r * starRingEnd ℂ (E pt r)).re) unitCell :=
      integrableOn_continuous hcont_CE
    have hint_C : IntegrableOn (fun pt => z'⁻¹ * ((ε pt)⁻¹ * normSquared (C pt))) unitCell :=
      (integrableOn_inv_eps_mul_curl hε k h).const_mul z'⁻¹
    have hint_E1 : IntegrableOn (fun pt => normSquared (E pt)) unitCell :=
      integrableOn_continuous hcont_E
    have hint_wE : IntegrableOn (fun pt => w pt * normSquared (E pt)) unitCell := by
      obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact unitCell).exists_bound_of_continuousOn hcont_E.continuousOn
      refine integrableOn_of_bound_unitCell (hwm.aestronglyMeasurable.mul hcont_E.aestronglyMeasurable) (max B 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with pt hpt
      have hnb := hB pt hpt
      rw [Real.norm_of_nonneg (normSquared_nonneg _)] at hnb
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 pt) (normSquared_nonneg _))]
      calc w pt * normSquared (E pt) ≤ 1 * normSquared (E pt) :=
            mul_le_mul_of_nonneg_right (hw1 pt) (normSquared_nonneg _)
        _ = normSquared (E pt) := one_mul _
        _ ≤ B := hnb
        _ ≤ max B 0 := le_max_left _ _
    have hint_E2 : IntegrableOn (fun pt => z' * (normSquared (E pt) + (4 / 25 : ℝ) * (w pt * normSquared (E pt)))) unitCell :=
      (hint_E1.add (hint_wE.const_mul (4 / 25 : ℝ))).const_mul z'
    have hae_amgm : ∀ᵐ pt ∂volume.restrict unitCell,
        2 * ∑ r : Fin 3, (C pt r * starRingEnd ℂ (E pt r)).re ≤
        z'⁻¹ * ((ε pt)⁻¹ * normSquared (C pt)) +
        z' * (normSquared (E pt) + (4 / 25 : ℝ) * (w pt * normSquared (E pt))) := by
      filter_upwards [hε.2.2, hε_eq] with pt hpt hpt_eq
      have hεp : 0 < ε pt := by linarith [hpt.1]
      set α : ℝ := (z' * ε pt)⁻¹
      have hαp : 0 < α := inv_pos.mpr (mul_pos hz'_pos hεp)
      have hcoord : ∀ r : Fin 3,
          2 * (C pt r * starRingEnd ℂ (E pt r)).re ≤
          α * Complex.normSq (C pt r) + α⁻¹ * Complex.normSq (E pt r) := by
        intro r
        let s : ℝ := Real.sqrt α
        let sinv : ℝ := (Real.sqrt α)⁻¹
        let αinv : ℝ := α⁻¹
        have hnn := Complex.normSq_nonneg ((s : ℂ) * C pt r - (sinv : ℂ) * E pt r)
        rw [normSq_eq_re_mul_conj] at hnn
        have hexp_r : ((s : ℂ) * C pt r - (sinv : ℂ) * E pt r) *
            starRingEnd ℂ ((s : ℂ) * C pt r - (sinv : ℂ) * E pt r) =
            ((α : ℂ) * (C pt r * starRingEnd ℂ (C pt r))) +
            ((αinv : ℂ) * (E pt r * starRingEnd ℂ (E pt r))) -
            (C pt r * starRingEnd ℂ (E pt r) + E pt r * starRingEnd ℂ (C pt r)) := by
          simp only [map_sub, map_mul, Complex.conj_ofReal]
          have hs1 : (s : ℂ) * (s : ℂ) = (α : ℂ) := by
            rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (Real.mul_self_sqrt (le_of_lt hαp))
          have hs2 : (sinv : ℂ) * (sinv : ℂ) = (αinv : ℂ) := by
            rw [← Complex.ofReal_mul]
            have hinv_sq : sinv * sinv = αinv := by
              simp only [sinv, αinv, ← mul_inv, Real.mul_self_sqrt (le_of_lt hαp)]
            exact congrArg Complex.ofReal hinv_sq
          have hs3 : (s : ℂ) * (sinv : ℂ) = 1 := by
            rw [← Complex.ofReal_mul]
            have h1 : s * sinv = 1 := mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hαp))
            rw [h1, Complex.ofReal_one]
          calc ((s : ℂ) * C pt r - (sinv : ℂ) * E pt r) *
                ((s : ℂ) * starRingEnd ℂ (C pt r) - (sinv : ℂ) * starRingEnd ℂ (E pt r))
              = ((s : ℂ) * (s : ℂ)) * (C pt r * starRingEnd ℂ (C pt r)) +
                ((sinv : ℂ) * (sinv : ℂ)) * (E pt r * starRingEnd ℂ (E pt r)) -
                ((s : ℂ) * (sinv : ℂ)) *
                  (C pt r * starRingEnd ℂ (E pt r) + E pt r * starRingEnd ℂ (C pt r)) := by ring
            _ = _ := by rw [hs1, hs2, hs3, one_mul]
        rw [hexp_r] at hnn
        have hre_sym : (E pt r * starRingEnd ℂ (C pt r)).re = (C pt r * starRingEnd ℂ (E pt r)).re := by
          rw [← Complex.conj_re (C pt r * starRingEnd ℂ (E pt r)), map_mul, Complex.conj_conj, mul_comm]
        have hre_c : ((α : ℂ) * (C pt r * starRingEnd ℂ (C pt r))).re = α * Complex.normSq (C pt r) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← normSq_eq_re_mul_conj]
        have hre_e : ((αinv : ℂ) * (E pt r * starRingEnd ℂ (E pt r))).re = αinv * Complex.normSq (E pt r) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← normSq_eq_re_mul_conj]
        rw [Complex.sub_re, Complex.add_re, Complex.add_re, hre_c, hre_e, hre_sym] at hnn
        linarith
      have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hcoord r
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      unfold normSquared
      have hα1 : α = z'⁻¹ * (ε pt)⁻¹ := by simp only [α, mul_inv]
      have hα2 : α⁻¹ = z' * (1 + (4 / 25 : ℝ) * w pt) := by
        simp only [α, inv_inv, hpt_eq]
      rw [hα2, hα1] at hsum
      linarith
    have hint_rhs : IntegrableOn (fun pt =>
        z'⁻¹ * ((ε pt)⁻¹ * normSquared (C pt)) +
        z' * (normSquared (E pt) + (4 / 25 : ℝ) * (w pt * normSquared (E pt)))) unitCell :=
      hint_C.add hint_E2
    have hint_le := integral_mono_ae hint_lhs hint_rhs hae_amgm
    rw [integral_const_mul, hCE_int, integral_add hint_C hint_E2, integral_const_mul,
      integral_const_mul, integral_add hint_E1 (hint_wE.const_mul _), integral_const_mul] at hint_le
    have hI_E1 : ∫ pt in unitCell, normSquared (E pt) = ‖Φ_ME x‖ ^ 2 := by
      rw [integral_normSquared_fourierSum, ← modeEquiv_normSq k hk hk0 M_all (Φ_ME x)]
      have hsupp : (modeEquiv k hk hk0 M_all (Φ_ME x)).1.support ⊆ M_all := fun m hm => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M_all (Φ_ME x)).2.2 m hnot)
      exact (Finset.sum_subset hsupp fun m _ hm => by
        rw [Finsupp.notMem_support_iff.mp hm]; simp [normSquared]).symm
    have hI_wE : ∫ pt in unitCell, w pt * normSquared (E pt) =
        (⟪Φ_ME x, multOp w k hk hk0 M_all (Φ_ME x)⟫_ℂ).re :=
      (multOp_quad_re w hwm hw0 hw1 k hk hk0 M_all (Φ_ME x)).symm
    have hI_C : z'⁻¹ * ∫ pt in unitCell, (ε pt)⁻¹ * normSquared (C pt) ≤ ‖x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hS0_ray x hxS0) (inv_nonneg.mpr (le_of_lt hz'_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hz'_pos), one_mul] at h1
    rw [hI_E1, hI_wE] at hint_le
    rw [hΦ_diag x]
    linarith
  obtain ⟨U_F, hUF_dim, hUF_ineq⟩ := resolvent_cutoff_fin
    (fun idx : ModeIdx M_all => waveSq k idx.1.1) (multOp w k hk hk0 M_all)
    (multOp_isSymmetric w k hk hk0 M_all)
    (fun y => (multOp_bounds w hwm hw0 hw1 k hk hk0 M_all y).1)
    (fun y => (multOp_bounds w hwm hw0 hw1 k hk hk0 M_all y).2)
    z' (4 / 25) (2537 / 169) hz'_pos (by norm_num) (by linarith)
    (fun idx => lt_of_lt_of_le hz'_lt1 (hall_d_ge idx.1.1 idx.1.2))
    (keepIdxSet M_keep)
    (fun idx hidx => hK_lt idx.1.1 (Finset.mem_filter.mp hidx).2)
    (fun idx hidx => hnotSK_ge idx.1.1 (Finset.mem_sdiff.mp idx.1.2).2
      (fun hmK => hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmK⟩)))
    S_E 6 hSE_dim hSE_ineq
  refine ⟨U_F.map (embedKeepEquiv hsub_keep).toLinearMap, ?_, ?_⟩
  · rw [finrank_map_of_injective (embedKeepEquiv hsub_keep).toLinearMap U_F
      (fun a b h => Subtype.ext ((embedKeepEquiv hsub_keep).injective h))]
    exact hUF_dim
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨yF, hyF, rfl⟩
    have h1 := hUF_ineq yF hyF
    rw [embedKeepEquiv_multOp_eq hsub_keep w k hk hk0 yF] at h1
    rw [embedKeepEquiv_diag_sum hsub_keep (fun m =>
      ((2537 / 169 - (1 + 4 / 25) * z') * (waveSq k m - z') /
        ((4 / 25) * z' * (2537 / 169 - waveSq k m)))) yF] at h1
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun idx _ => by congr 1; ring

lemma upper_subspace_curl
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (v : Coordinates → ℝ) (hvm : AEMeasurable v (volume.restrict unitCell))
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (hchord : ∀ᵐ x ∂volume.restrict unitCell,
      (ε x)⁻¹ ≤ (25 / 29 : ℝ) * (1 + (4 / 25 : ℝ) * v x))
    (k : Coordinates) (hk : k ∈ reciprocalCell) (hk0 : k ≠ 0)
    (M_trial M_keep : Finset Mode) (hMtrial_card : M_trial.card = 71)
    (hsub : M_keep ⊆ M_trial)
    (htrial_bounds : ∀ m ∈ M_trial, 0 < waveSq k m ∧ waveSq k m ≤ 242 / 25)
    (hkeep_gt : ∀ m ∈ M_keep, (162 / 25 : ℝ) < waveSq k m)
    (hnotkeep_le : ∀ m ∈ M_trial, m ∉ M_keep → waveSq k m ≤ 162 / 25)
    (Z : ℝ) (hZ_pos : 0 < Z) (hKZ_gt : (242 / 25 : ℝ) < (29 / 25 : ℝ) * Z)
    (hZ_gt_s : (162 / 25 : ℝ) < Z)
    (hminMax : Z < minMax ε k 137) :
    ∃ U : Submodule ℂ (ModeSpace M_keep),
      6 ≤ Module.finrank ℂ U ∧
      ∀ y ∈ U,
        ∑ idx : ModeIdx M_keep,
          ((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - waveSq k idx.1.1) /
            ((4 / 25 : ℝ) * Z * (waveSq k idx.1.1 - (162 / 25 : ℝ)))) * ‖y.ofLp idx‖ ^ 2 ≤
          (⟪y, multOp v k hk hk0 M_keep y⟫_ℂ).re := by
  have hMtrial_dim : Module.finrank ℂ (ModeSpace M_trial) = 142 := by
    rw [finrank_modeSpace M_trial, hMtrial_card]
  have hmin_trial : ∀ S : Submodule ℂ (ModeSpace M_trial), Module.finrank ℂ S = 137 →
      ¬ (∃ M : ℝ, M < Z ∧ ∀ x ∈ S, (⟪x, curlOp ε k hk hk0 M_trial x⟫_ℂ).re ≤ M * ‖x‖ ^ 2) := by
    rintro S hSdim ⟨M, hMZ, hMle⟩
    let φ : ModeSpace M_trial →ₗ[ℂ] FourierField :=
      (supportedOn k M_trial).subtype.comp (modeEquiv k hk hk0 M_trial).toLinearMap
    have hφ_inj : Function.Injective φ :=
      Subtype.val_injective.comp (modeEquiv k hk hk0 M_trial).injective
    let SF : Submodule ℂ FourierField := S.map φ
    have hSF_tr : SF ≤ transverse k := by
      rintro _ ⟨x, _, rfl⟩
      exact (modeEquiv k hk hk0 M_trial x).2.1
    have hSF_fin : Module.Finite ℂ SF := Module.Finite.map S φ
    have hSF_dim : Module.finrank ℂ SF = 137 := by
      rw [finrank_map_of_injective φ S (fun a b h => Subtype.ext (hφ_inj h)), hSdim]
    have hSF_ne : {h | h ∈ SF ∧ h ≠ 0}.Nonempty := by
      have hpos : 0 < Module.finrank ℂ SF := by omega
      have hne_bot : SF ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; omega
      obtain ⟨h, hhS, hhne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨h, hhS, hhne⟩
    have hsup_le : sSup (rayleigh ε k '' {h | h ∈ SF ∧ h ≠ 0}) ≤ M := by
      refine csSup_le (hSF_ne.image _) ?_
      rintro _ ⟨h, ⟨⟨x, hxS, rfl⟩, hhne⟩, rfl⟩
      have hxne : x ≠ 0 := fun h0 => hhne (by simp [h0, φ])
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
      unfold rayleigh
      change (∫ pt in unitCell, (ε pt)⁻¹ * normSquared (blochCurl k (modeEquiv k hk hk0 M_trial x).1 pt)) /
        (modeEquiv k hk hk0 M_trial x).1.sum (fun _ a => normSquared a) ≤ M
      rw [← curlOp_quad_re hε k hk hk0 M_trial x, modeEquiv_normSq k hk hk0 M_trial x,
        div_le_iff₀ hnorm_pos]
      exact hMle x hxS
    have hle_min : minMax ε k 137 ≤ sSup (rayleigh ε k '' {h | h ∈ SF ∧ h ≠ 0}) := by
      refine csInf_le ⟨0, ?_⟩ ⟨SF, hSF_tr, hSF_fin, hSF_dim, rfl⟩
      rintro _ ⟨T, hTtr, hTfin, hTdim, rfl⟩
      have : Module.Finite ℂ T := hTfin
      have hTne : ∃ h ∈ T, h ≠ 0 := by
        have hpos : 0 < Module.finrank ℂ T := by omega
        have hbot : T ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hpos; omega
        exact Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rcases hTne with ⟨h, hhT, hhne⟩
      exact (rayleigh_nonneg hε k h).trans
        (le_csSup (rayleigh_bddAbove_of_finite hε k T hTtr) ⟨h, ⟨hhT, hhne⟩, rfl⟩)
    linarith
  obtain ⟨U₀, hU0_dim, hU0_ge⟩ := upper_trial_subspace
    (curlOp_isSymmetric ε k hk hk0 M_trial) 142 137 hMtrial_dim (by norm_num) Z hmin_trial
  let Ψ : ModeSpace M_trial →ₗ[ℂ] ModeSpace M_trial :=
    scaledCurlOp k hk hk0 M_trial (fun _ => 1)
  have hΨ_diag : ∀ x : ModeSpace M_trial,
      ∑ idx : ModeIdx M_trial, (waveSq k idx.1.1)⁻¹ * ‖(Ψ x).ofLp idx‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    have hterm : ∀ m : M_trial,
        ∑ a : Fin 2, (waveSq k m.1)⁻¹ * ‖(Ψ x).ofLp (m, a)‖ ^ 2 =
          normSquared ((modeEquiv k hk hk0 M_trial x).1 m.1) := by
      intro m
      rw [← Finset.mul_sum, scaledCurlOp_mode_normSq k hk hk0 M_trial _ x m]
      have hdp : waveSq k m.1 ≠ 0 := ne_of_gt (htrial_bounds m.1 m.2).1
      field_simp
    simp_rw [hterm, modeEquiv_normSq_at_mode]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hΨ_inj : Function.Injective Ψ := by
    intro x₁ x₂ heq
    have hdiff : Ψ (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    have h0 : ‖x₁ - x₂‖ ^ 2 = 0 := by rw [← hΨ_diag (x₁ - x₂), hdiff]; simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let S_C : Submodule ℂ (ModeSpace M_trial) := U₀.map Ψ
  have hSC_dim : 6 ≤ Module.finrank ℂ S_C := by
    rw [finrank_map_of_injective Ψ U₀ (fun a b h => Subtype.ext (hΨ_inj h))]
    omega
  have hSC_ineq : ∀ y ∈ S_C,
      ∑ idx : ModeIdx M_trial, (waveSq k idx.1.1)⁻¹ * ‖y.ofLp idx‖ ^ 2 ≤
        ((29 / 25 : ℝ) * Z)⁻¹ * (‖y‖ ^ 2 + (4 / 25 : ℝ) * (⟪y, multOp v k hk hk0 M_trial y⟫_ℂ).re) := by
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hxU0, rfl⟩
    have h1 := hU0_ge x hxU0
    rw [curlOp_quad_re hε k hk hk0 M_trial x] at h1
    have hcurl_eq : ∀ pt, blochCurl k (modeEquiv k hk hk0 M_trial x).1 pt =
        ∑ m ∈ M_trial, planeWave m pt • (modeEquiv k hk hk0 M_trial (Ψ x)).1 m := by
      intro pt
      unfold blochCurl Finsupp.sum
      have hsupp : (modeEquiv k hk hk0 M_trial x).1.support ⊆ M_trial := fun m hm => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M_trial x).2.2 m hnot)
      rw [Finset.sum_subset hsupp fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm]; simp]
      refine Finset.sum_congr rfl fun m hm => by
        rw [scaledCurlOp_apply_mode k hk hk0 M_trial (fun _ => 1) x hm]
        simp
    set C : Coordinates → Amplitude :=
      fun pt => ∑ m ∈ M_trial, planeWave m pt • (modeEquiv k hk hk0 M_trial (Ψ x)).1 m
    have hcont_C : Continuous (fun pt => normSquared (C pt)) := by
      have : (fun pt => normSquared (C pt)) = fun pt => normSquared (blochCurl k (modeEquiv k hk hk0 M_trial x).1 pt) := by
        ext pt; rw [hcurl_eq pt]
      rw [this]; exact continuous_normSquared_blochCurl k _
    have hint_C1 : IntegrableOn (fun pt => normSquared (C pt)) unitCell :=
      integrableOn_continuous hcont_C
    have hint_vC : IntegrableOn (fun pt => v pt * normSquared (C pt)) unitCell := by
      obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact unitCell).exists_bound_of_continuousOn hcont_C.continuousOn
      refine integrableOn_of_bound_unitCell (hvm.aestronglyMeasurable.mul hcont_C.aestronglyMeasurable) (max B 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with pt hpt
      have hnb := hB pt hpt
      rw [Real.norm_of_nonneg (normSquared_nonneg _)] at hnb
      rw [Real.norm_of_nonneg (mul_nonneg (hv0 pt) (normSquared_nonneg _))]
      calc v pt * normSquared (C pt) ≤ 1 * normSquared (C pt) :=
            mul_le_mul_of_nonneg_right (hv1 pt) (normSquared_nonneg _)
        _ = normSquared (C pt) := one_mul _
        _ ≤ B := hnb
        _ ≤ max B 0 := le_max_left _ _
    have hint_rhs : IntegrableOn (fun pt => (25 / 29 : ℝ) * (normSquared (C pt) + (4 / 25 : ℝ) * (v pt * normSquared (C pt)))) unitCell :=
      (hint_C1.add (hint_vC.const_mul (4 / 25 : ℝ))).const_mul (25 / 29 : ℝ)
    have hle_int : ∫ pt in unitCell, (ε pt)⁻¹ * normSquared (blochCurl k (modeEquiv k hk hk0 M_trial x).1 pt) ≤
        ∫ pt in unitCell, (25 / 29 : ℝ) * (normSquared (C pt) + (4 / 25 : ℝ) * (v pt * normSquared (C pt))) := by
      refine integral_mono_ae (integrableOn_inv_eps_mul_curl hε k _) hint_rhs ?_
      filter_upwards [hchord] with pt hpt
      rw [hcurl_eq pt]
      have := mul_le_mul_of_nonneg_right hpt (normSquared_nonneg (C pt))
      linarith
    rw [integral_const_mul, integral_add hint_C1 (hint_vC.const_mul _), integral_const_mul] at hle_int
    have hI1 : ∫ pt in unitCell, normSquared (C pt) = ‖Ψ x‖ ^ 2 := by
      rw [integral_normSquared_fourierSum, ← modeEquiv_normSq k hk hk0 M_trial (Ψ x)]
      have hsupp : (modeEquiv k hk hk0 M_trial (Ψ x)).1.support ⊆ M_trial := fun m hm => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hm ((modeEquiv k hk hk0 M_trial (Ψ x)).2.2 m hnot)
      exact (Finset.sum_subset hsupp fun m _ hm => by
        rw [Finsupp.notMem_support_iff.mp hm]; simp [normSquared]).symm
    have hI2 : ∫ pt in unitCell, v pt * normSquared (C pt) =
        (⟪Ψ x, multOp v k hk hk0 M_trial (Ψ x)⟫_ℂ).re :=
      (multOp_quad_re v hvm hv0 hv1 k hk hk0 M_trial (Ψ x)).symm
    rw [hI1, hI2] at hle_int
    have hcomb : Z * ‖x‖ ^ 2 ≤ (25 / 29 : ℝ) * (‖Ψ x‖ ^ 2 + (4 / 25 : ℝ) * (⟪Ψ x, multOp v k hk hk0 M_trial (Ψ x)⟫_ℂ).re) :=
      h1.trans hle_int
    rw [hΨ_diag x]
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hZ_pos))
    have hcoef : Z⁻¹ * (25 / 29 : ℝ) = ((29 / 25 : ℝ) * Z)⁻¹ := by
      have : Z ≠ 0 := ne_of_gt hZ_pos
      field_simp
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ_pos), one_mul, ← mul_assoc, hcoef] at hdiv
  obtain ⟨U_F, hUF_dim, hUF_ineq⟩ := resolvent_cutoff_fin
    (fun idx : ModeIdx M_trial => (waveSq k idx.1.1)⁻¹) (multOp v k hk hk0 M_trial)
    (multOp_isSymmetric v k hk hk0 M_trial)
    (fun y => (multOp_bounds v hvm hv0 hv1 k hk hk0 M_trial y).1)
    (fun y => (multOp_bounds v hvm hv0 hv1 k hk hk0 M_trial y).2)
    ((29 / 25 : ℝ) * Z)⁻¹ (4 / 25) (25 / 162)
    (inv_pos.mpr (by positivity)) (by norm_num)
    (by
      have h1 : (1 + (4 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z)⁻¹ = Z⁻¹ := by
        have : Z ≠ 0 := ne_of_gt hZ_pos; field_simp; ring
      rw [h1]
      have : Z⁻¹ < (162 / 25 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hZ_gt_s
      linarith)
    (fun idx => inv_strictAnti₀ (htrial_bounds idx.1.1 idx.1.2).1
      (lt_of_le_of_lt (htrial_bounds idx.1.1 idx.1.2).2 hKZ_gt))
    (keepIdxSet M_keep)
    (fun idx hidx => by
      have hgt := hkeep_gt idx.1.1 (Finset.mem_filter.mp hidx).2
      have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 162 / 25) hgt
      linarith)
    (fun idx hidx => by
      have hle := hnotkeep_le idx.1.1 idx.1.2
        (fun hmK => hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmK⟩))
      have := inv_anti₀ (htrial_bounds idx.1.1 idx.1.2).1 hle
      linarith)
    S_C 6 hSC_dim hSC_ineq
  refine ⟨U_F.map (embedKeepEquiv hsub).toLinearMap, ?_, ?_⟩
  · rw [finrank_map_of_injective (embedKeepEquiv hsub).toLinearMap U_F
      (fun a b h => Subtype.ext ((embedKeepEquiv hsub).injective h))]
    exact hUF_dim
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨yF, hyF, rfl⟩
    have h1 := hUF_ineq yF hyF
    rw [embedKeepEquiv_multOp_eq hsub v k hk hk0 yF] at h1
    rw [embedKeepEquiv_diag_sum hsub (fun m =>
      ((25 / 162 - (1 + 4 / 25) * ((29 / 25) * Z)⁻¹) * ((waveSq k m)⁻¹ - ((29 / 25) * Z)⁻¹) /
        ((4 / 25) * ((29 / 25) * Z)⁻¹ * (25 / 162 - (waveSq k m)⁻¹)))) yF] at h1
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    have hd_gt := hkeep_gt idx.1.1 idx.1.2
    have hZp : Z ≠ 0 := ne_of_gt hZ_pos
    have hdp : waveSq k idx.1.1 ≠ 0 := by linarith
    have hds : waveSq k idx.1.1 - 162 / 25 ≠ 0 := by linarith
    have hds2 : (25 / 162 : ℝ) - (waveSq k idx.1.1)⁻¹ ≠ 0 := by
      have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 162 / 25) hd_gt
      linarith
    field_simp
    ring

/-! ## 3. Shell-sum identities and computational properties -/

lemma modesKeepL_props :
    (∀ g ∈ modesKeepLNat, (g.1 + g.2.1 + g.2.2) % 2 = 0 ∧ 0 < dScaledLNat g ∧
      0 < (bL (dScaledLNat g)).1 ∧ 0 < (bL (dScaledLNat g)).2) ∧
    (∀ r ∈ orbitRepsL, r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2 ∧
      (r.1 + r.2.1 + r.2.2) % 2 = 0 ∧ r ≠ (0, 0, 0)) := by
  decide

lemma modesKeepU_props :
    (∀ g ∈ modesKeepUNat, (g.1 + g.2.1 + g.2.2) % 2 = 0 ∧ 0 < dScaledUNat g ∧
      0 < (bU (dScaledUNat g)).1 ∧ 0 < (bU (dScaledUNat g)).2) ∧
    (∀ g ∈ modesTrialUNat, (g.1 + g.2.1 + g.2.2) % 2 = 0 ∧ 0 < dScaledUNat g) ∧
    (∀ r ∈ orbitRepsU, r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2 ∧
      (r.1 + r.2.1 + r.2.2) % 2 = 0 ∧ r ≠ (0, 0, 0)) := by
  decide

lemma modesSkipL_even : ∀ g ∈ modesSkipLNat, (g.1 + g.2.1 + g.2.2) % 2 = 0 := by decide

lemma modesSkipL_lt : ∀ g ∈ modesSkipLNat, dScaledLNat g < 1757 := by decide
lemma modesKeepL_bounds : ∀ g ∈ modesKeepLNat, 1757 ≤ dScaledLNat g ∧ dScaledLNat g < 2537 := by decide
lemma modesKeepU_sub_trialU : ∀ g ∈ modesKeepUNat, g ∈ modesTrialUNat := by decide
lemma modesTrialU_le : ∀ g ∈ modesTrialUNat, dScaledUNat g ≤ 242 := by decide
lemma modesKeepU_gt : ∀ g ∈ modesKeepUNat, 162 < dScaledUNat g := by decide
lemma modesTrialU_notKeep_le : ∀ g ∈ modesTrialUNat, g ∉ modesKeepUNat → dScaledUNat g ≤ 162 := by decide

lemma lower_orbits_all_ok :
    (orbitRepsL.all (checkOneOrbit modesKeepLNat 13 4 4 3 52 bL 215000 371000 162000)) = true := by
  have hsplit : orbitRepsL =
      orbitRepsL.take 9 ++ (orbitRepsL.drop 9).take 9 ++
      (orbitRepsL.drop 18).take 9 ++ orbitRepsL.drop 27 := by decide
  rw [hsplit]
  simp only [List.all_append, lower_orbits_ok_0, lower_orbits_ok_1, lower_orbits_ok_2,
    lower_orbits_ok_3, Bool.and_self]

def shellsL : List (ℕ × ℕ) :=
  [(1757, 2), (1809, 4), (1835, 2), (1861, 4), (1913, 2), (1939, 2), (1965, 4),
   (2043, 2), (2069, 4), (2121, 2), (2147, 4), (2225, 4), (2277, 2), (2329, 5),
   (2355, 2), (2381, 2), (2433, 3), (2459, 3), (2485, 4)]

def shellsU : List (ℕ × ℕ) :=
  [(182, 6), (192, 1), (202, 6), (212, 6), (222, 6), (242, 9)]

lemma shellsL_check :
    (∀ g ∈ modesKeepLNat, dScaledLNat g ∈ shellsL.map Prod.fst) ∧
    (shellsL.map Prod.fst).Nodup ∧
    (∀ p ∈ shellsL, modesKeepLNat.countP (fun g => dScaledLNat g == p.1) = p.2) := by
  decide

lemma shellsU_check :
    (∀ g ∈ modesKeepUNat, dScaledUNat g ∈ shellsU.map Prod.fst) ∧
    (shellsU.map Prod.fst).Nodup ∧
    (∀ p ∈ shellsU, modesKeepUNat.countP (fun g => dScaledUNat g == p.1) = p.2) := by
  decide

lemma sum_by_shells (modes : List (ℕ × ℕ × ℕ)) (hnd : modes.Nodup) (dFn : ℕ × ℕ × ℕ → ℕ)
    (shells : List (ℕ × ℕ))
    (hmaps : ∀ g ∈ modes, dFn g ∈ shells.map Prod.fst)
    (hsh_nd : (shells.map Prod.fst).Nodup)
    (hcnt : ∀ p ∈ shells, modes.countP (fun g => dFn g == p.1) = p.2)
    (F : ℕ → ℝ) :
    ∑ g ∈ modes.toFinset, F (dFn g) =
      (shells.map fun p => (p.2 : ℝ) * F p.1).sum := by
  have hmaps_fs : ∀ g ∈ modes.toFinset, dFn g ∈ (shells.map Prod.fst).toFinset := by
    intro g hg; exact List.mem_toFinset.mpr (hmaps g (List.mem_toFinset.mp hg))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_fs]
  have hfiber : ∀ s ∈ (shells.map Prod.fst).toFinset,
      ∑ g ∈ modes.toFinset.filter (fun g => dFn g = s), F (dFn g) =
      ((modes.countP (fun g => dFn g == s) : ℕ) : ℝ) * F s := by
    intro s _
    have hconst : ∑ g ∈ modes.toFinset.filter (fun g => dFn g = s), F (dFn g) =
        ∑ _g ∈ modes.toFinset.filter (fun g => dFn g = s), F s :=
      Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_eq : (modes.toFinset.filter (fun g => dFn g = s)).card =
        modes.countP (fun g => dFn g == s) := by
      have hfil : modes.toFinset.filter (fun g => dFn g = s) =
          (modes.filter (fun g => dFn g == s)).toFinset := by
        ext g; simp [List.mem_toFinset]
      rw [hfil, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]
    exact_mod_cast hcard_eq
  rw [Finset.sum_congr rfl hfiber]
  rw [List.sum_toFinset (fun x => ((modes.countP (fun g => dFn g == x) : ℕ) : ℝ) * F x) hsh_nd,
    List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, hcnt p hp]

/-! ## 4. Lower Test at `k_L = (4/13, 4/13, 3/13)` -/

def kL_cart : Fin 3 → ℝ := fun i =>
  match i with
  | ⟨0, _⟩ => 4 / 13
  | ⟨1, _⟩ => 4 / 13
  | ⟨2, _⟩ => 3 / 13

lemma kL_nonint : ¬ ∀ i : Fin 3, ∃ n : ℤ, kL_cart i = n := by
  intro h
  rcases h 0 with ⟨n, hn⟩
  simp only [kL_cart] at hn
  have h1 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : (n : ℝ) < 1 := by linarith
  have h1z : (0 : ℤ) < n := by exact_mod_cast h1
  have h2z : n < 1 := by exact_mod_cast h2
  omega

lemma waveSq_mOf_kL (σ : B3) (g : ℕ × ℕ × ℕ) (hg : (g.1 + g.2.1 + g.2.2) % 2 = 0) :
    waveSq (kRed kL_cart σ) (mOf kL_cart σ (natTripleToMode g)) = (dScaledLNat g : ℝ) / 169 := by
  have hev : isEven (natTripleToMode g) := by simp only [isEven, natTripleToMode]; omega
  rw [waveSq_mOf kL_cart σ hev, Fin.sum_univ_three]
  simp only [kL_cart, natTripleToMode, dScaledLNat]
  push_cast
  simp_rw [← sq, absDiffNat_cast_sq]
  push_cast
  ring

lemma lower_mode_classify (σ : B3) (m : Mode) :
    (m ∉ (modesSkipLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).toFinset →
      (1757 / 169 : ℝ) ≤ waveSq (kRed kL_cart σ) m) ∧
    (m ∉ (modesSkipLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).toFinset →
     m ∉ (modesKeepLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).toFinset →
      (2537 / 169 : ℝ) ≤ waveSq (kRed kL_cart σ) m) := by
  let g : Mode := actZ (B3_inv σ) (T_int (m - mShift kL_cart σ))
  have hg_ev : isEven g := actZ_isEven (B3_inv σ) (T_int_isEven _)
  have hm_eq : mOf kL_cart σ g = m := by
    simp only [mOf, g, actZ_inv_right, T_int_left_inv, sub_add_cancel]
  have hwsq : waveSq (kRed kL_cart σ) m = ∑ i : Fin 3, (kL_cart i + (g i : ℝ)) ^ 2 := by
    rw [← hm_eq, waveSq_mOf kL_cart σ hg_ev]
  have hbounded : waveSq (kRed kL_cart σ) m < 2537 / 169 →
      ∃ p : ℕ × ℕ × ℕ, natTripleToMode p = g ∧ p.1 < 9 ∧ p.2.1 < 9 ∧ p.2.2 < 9 ∧
        (p.1 + p.2.1 + p.2.2) % 2 = 0 ∧
        waveSq (kRed kL_cart σ) m = (dScaledLNat p : ℝ) / 169 := by
    intro hlt
    rw [hwsq, Fin.sum_univ_three] at hlt
    simp only [kL_cart] at hlt
    have h0b : -4 ≤ g 0 ∧ g 0 ≤ 4 := by
      have : ((4 / 13 : ℝ) + (g 0 : ℝ)) ^ 2 < 2537 / 169 := by
        nlinarith [sq_nonneg ((4 / 13 : ℝ) + (g 1 : ℝ)), sq_nonneg ((3 / 13 : ℝ) + (g 2 : ℝ))]
      have hlo : (-5 : ℝ) < (g 0 : ℝ) := by nlinarith
      have hhi : (g 0 : ℝ) < 5 := by nlinarith
      have hloz : (-5 : ℤ) < g 0 := by exact_mod_cast hlo
      have hhiz : g 0 < 5 := by exact_mod_cast hhi
      omega
    have h1b : -4 ≤ g 1 ∧ g 1 ≤ 4 := by
      have : ((4 / 13 : ℝ) + (g 1 : ℝ)) ^ 2 < 2537 / 169 := by
        nlinarith [sq_nonneg ((4 / 13 : ℝ) + (g 0 : ℝ)), sq_nonneg ((3 / 13 : ℝ) + (g 2 : ℝ))]
      have hlo : (-5 : ℝ) < (g 1 : ℝ) := by nlinarith
      have hhi : (g 1 : ℝ) < 5 := by nlinarith
      have hloz : (-5 : ℤ) < g 1 := by exact_mod_cast hlo
      have hhiz : g 1 < 5 := by exact_mod_cast hhi
      omega
    have h2b : -4 ≤ g 2 ∧ g 2 ≤ 4 := by
      have : ((3 / 13 : ℝ) + (g 2 : ℝ)) ^ 2 < 2537 / 169 := by
        nlinarith [sq_nonneg ((4 / 13 : ℝ) + (g 0 : ℝ)), sq_nonneg ((4 / 13 : ℝ) + (g 1 : ℝ))]
      have hlo : (-5 : ℝ) < (g 2 : ℝ) := by nlinarith
      have hhi : (g 2 : ℝ) < 5 := by nlinarith
      have hloz : (-5 : ℤ) < g 2 := by exact_mod_cast hlo
      have hhiz : g 2 < 5 := by exact_mod_cast hhi
      omega
    let p : ℕ × ℕ × ℕ := ((g 0 + 4).toNat, (g 1 + 4).toNat, (g 2 + 4).toNat)
    have hp_eq : natTripleToMode p = g := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [natTripleToMode, p] <;> omega
    have hp_ev : (p.1 + p.2.1 + p.2.2) % 2 = 0 := by
      simp only [isEven] at hg_ev; simp only [p]; omega
    refine ⟨p, hp_eq, by simp [p]; omega, by simp [p]; omega, by simp [p]; omega, hp_ev, ?_⟩
    rw [← hm_eq, ← hp_eq, waveSq_mOf_kL σ p hp_ev]
  constructor
  · intro hnotS
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp_eq, h0, h1, h2, hp_ev, hw_p⟩ := hbounded (by linarith)
    have hd_lt : dScaledLNat p < 1757 := by
      rw [hw_p] at hlt
      have : (dScaledLNat p : ℝ) < 1757 := by linarith
      exact_mod_cast this
    have hp_in : p ∈ modesSkipLNat :=
      (modes_complete ⟨p.1, h0⟩ ⟨p.2.1, h1⟩ ⟨p.2.2, h2⟩ hp_ev).1.mp hd_lt
    apply hnotS
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨p, hp_in, by rw [hp_eq, hm_eq]⟩
  · intro hnotS hnotK
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp_eq, h0, h1, h2, hp_ev, hw_p⟩ := hbounded hlt
    have hd_lt : dScaledLNat p < 2537 := by
      rw [hw_p] at hlt
      have : (dScaledLNat p : ℝ) < 2537 := by linarith
      exact_mod_cast this
    by_cases h1757 : dScaledLNat p < 1757
    · have hp_in : p ∈ modesSkipLNat :=
        (modes_complete ⟨p.1, h0⟩ ⟨p.2.1, h1⟩ ⟨p.2.2, h2⟩ hp_ev).1.mp h1757
      apply hnotS
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, hp_in, by rw [hp_eq, hm_eq]⟩
    · push Not at h1757
      have hp_in : p ∈ modesKeepLNat :=
        (modes_complete ⟨p.1, h0⟩ ⟨p.2.1, h1⟩ ⟨p.2.2, h2⟩ hp_ev).2.1.mp ⟨h1757, hd_lt⟩
      apply hnotK
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, hp_in, by rw [hp_eq, hm_eq]⟩

lemma lower_single_sigma_delta
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hε_eq : ∀ᵐ x ∂volume.restrict unitCell, ε x = 1 + (4 / 25 : ℝ) * w x)
    (f : ℝ) (hf_eq : f = ∫ x in unitCell, w x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (σ : B3) (z' : ℝ)
    (hz'_pos : 0 < z') (hz'_lt1 : z' < 1757 / 169)
    (hminMax : minMax ε (kRed kL_cart σ) 136 < z') :
    let βg (g : ℕ × ℕ × ℕ) : ℝ :=
      ((1 - f) * ((bL (dScaledLNat g)).1 : ℝ) + f * ((bL (dScaledLNat g)).2 : ℝ)) / 1000000
    (6 : ℝ) ≤
      (∑ g ∈ modesKeepLNat.toFinset,
        2 * (1 - βg g * (((2537 / 169 : ℝ) - (29 / 25) * z') *
          ((dScaledLNat g : ℝ) / 169 - z') /
          ((4 / 25) * ((2537 / 169 : ℝ) - (dScaledLNat g : ℝ) / 169)) - z' * f)) ^ 2) +
      z' ^ 2 * ∑ g ∈ modesKeepLNat.toFinset, ∑ h ∈ modesKeepLNat.toFinset,
        if g = h then (0 : ℝ)
        else βg g * βg h *
          (1 + (∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) *
                 (kL_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
            ((∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
             (∑ s : Fin 3, (kL_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
          Complex.normSq (fourierCoeff w (mOf kL_cart σ (natTripleToMode g) -
            mOf kL_cart σ (natTripleToMode h))) := by
  intro βg
  set k := kRed kL_cart σ
  have hk : k ∈ reciprocalCell := kRed_mem_reciprocalCell kL_cart σ
  have hk0 : k ≠ 0 := kRed_ne_zero_of_nonint kL_nonint σ
  obtain ⟨M_skip, hMskip⟩ : ∃ M : Finset Mode,
      M = (modesSkipLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).toFinset := ⟨_, rfl⟩
  obtain ⟨M_keep, hMkeep⟩ : ∃ M : Finset Mode,
      M = (modesKeepLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).toFinset := ⟨_, rfl⟩
  have hmOf_skip_inj : ∀ g₁ ∈ modesSkipLNat, ∀ g₂ ∈ modesSkipLNat,
      mOf kL_cart σ (natTripleToMode g₁) = mOf kL_cart σ (natTripleToMode g₂) → g₁ = g₂ := by
    intro g₁ h1 g₂ h2 heq
    have he1 : isEven (natTripleToMode g₁) := by
      have := modesSkipL_even g₁ h1; simp only [isEven, natTripleToMode]; omega
    have he2 : isEven (natTripleToMode g₂) := by
      have := modesSkipL_even g₂ h2; simp only [isEven, natTripleToMode]; omega
    exact natTripleToMode_inj (mOf_inj kL_cart σ he1 he2 heq)
  have hMskip_card : M_skip.card = 65 := by
    rw [hMskip]
    have hnd : (modesSkipLNat.map (fun g => mOf kL_cart σ (natTripleToMode g))).Nodup :=
      modes_props_ok.2.1.map_on hmOf_skip_inj
    rw [List.toFinset_card_of_nodup hnd, List.length_map, modes_props_ok.1]
  have hdisj_SK : Disjoint M_skip M_keep := by
    rw [hMskip, hMkeep, Finset.disjoint_left]
    intro m hmS hmK
    rcases List.mem_map.mp (List.mem_toFinset.mp hmS) with ⟨g₁, hg1, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hmK) with ⟨g₂, hg2, heq⟩
    have h1 := modesSkipL_even g₁ hg1
    have h2 := (modesKeepL_props.1 g₂ hg2).1
    have he1 : isEven (natTripleToMode g₁) := by simp only [isEven, natTripleToMode]; omega
    have he2 : isEven (natTripleToMode g₂) := by simp only [isEven, natTripleToMode]; omega
    have hgeq : g₁ = g₂ := natTripleToMode_inj (mOf_inj kL_cart σ he2 he1 heq).symm
    subst hgeq
    have hlt : dScaledLNat g₁ < 1757 := modesSkipL_lt g₁ hg1
    have hge : 1757 ≤ dScaledLNat g₁ := (modesKeepL_bounds g₁ hg2).1
    omega
  have hK_lt : ∀ m ∈ M_keep, waveSq k m < 2537 / 169 := by
    intro m hm
    rw [hMkeep] at hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    rw [waveSq_mOf_kL σ g (modesKeepL_props.1 g hg).1]
    have hlt : dScaledLNat g < 2537 := (modesKeepL_bounds g hg).2
    have : (dScaledLNat g : ℝ) < 2537 := by exact_mod_cast hlt
    linarith
  obtain ⟨U, hU_dim, hU_raw⟩ := lower_subspace_electric hε w hwm hw0 hw1 hε_eq
    k hk hk0 M_skip M_keep hMskip_card hdisj_SK
    (fun m hm => (lower_mode_classify σ m).1 (by rwa [← hMskip]))
    (fun m h1 h2 => (lower_mode_classify σ m).2 (by rwa [← hMskip]) (by rwa [← hMkeep]))
    hK_lt z' hz'_pos hz'_lt1 hminMax
  let AL (m : Mode) : ℝ :=
    ((2537 / 169 : ℝ) - (29 / 25) * z') * (waveSq k m - z') /
      ((4 / 25) * ((2537 / 169 : ℝ) - waveSq k m)) - z' * f
  let βm (m : Mode) : ℝ :=
    if h : ∃ g ∈ modesKeepLNat, mOf kL_cart σ (natTripleToMode g) = m then βg h.choose else 1
  have hmOf_keep_inj : ∀ g₁ ∈ modesKeepLNat, ∀ g₂ ∈ modesKeepLNat,
      mOf kL_cart σ (natTripleToMode g₁) = mOf kL_cart σ (natTripleToMode g₂) → g₁ = g₂ := by
    intro g₁ h1 g₂ h2 heq
    have he1 : isEven (natTripleToMode g₁) := by
      have := (modesKeepL_props.1 g₁ h1).1; simp only [isEven, natTripleToMode]; omega
    have he2 : isEven (natTripleToMode g₂) := by
      have := (modesKeepL_props.1 g₂ h2).1; simp only [isEven, natTripleToMode]; omega
    exact natTripleToMode_inj (mOf_inj kL_cart σ he1 he2 heq)
  have hβm_eq : ∀ g ∈ modesKeepLNat, βm (mOf kL_cart σ (natTripleToMode g)) = βg g := by
    intro g hg
    have hex : ∃ g' ∈ modesKeepLNat, mOf kL_cart σ (natTripleToMode g') = mOf kL_cart σ (natTripleToMode g) :=
      ⟨g, hg, rfl⟩
    simp only [βm, hex, ↓reduceDIte]
    rw [hmOf_keep_inj hex.choose hex.choose_spec.1 g hg hex.choose_spec.2]
  have hβm_pos : ∀ m ∈ M_keep, 0 < βm m := by
    intro m hm
    rw [hMkeep] at hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    rw [hβm_eq g hg]
    have hp := modesKeepL_props.1 g hg
    have hb1 : (0 : ℝ) < ((bL (dScaledLNat g)).1 : ℝ) := Nat.cast_pos.mpr hp.2.2.1
    have hb2 : (0 : ℝ) < ((bL (dScaledLNat g)).2 : ℝ) := Nat.cast_pos.mpr hp.2.2.2
    simp only [βg]
    have hnum : 0 < (1 - f) * ((bL (dScaledLNat g)).1 : ℝ) + f * ((bL (dScaledLNat g)).2 : ℝ) := by
      by_cases hf : f ≤ 1 / 2
      · have : 0 < 1 - f := by linarith
        nlinarith
      · have : 0 < f := by linarith
        nlinarith
    linarith
  have hU_ineq : ∀ y ∈ U,
      ∑ idx : ModeIdx M_keep, AL idx.1.1 * ‖y.ofLp idx‖ ^ 2 ≤
        z' * ((⟪y, multOp w k hk hk0 M_keep y⟫_ℂ).re - f * ‖y‖ ^ 2) := by
    intro y hy
    have hmul := mul_le_mul_of_nonneg_left (hU_raw y hy) (le_of_lt hz'_pos)
    rw [Finset.mul_sum] at hmul
    have hrew : ∑ idx : ModeIdx M_keep, AL idx.1.1 * ‖y.ofLp idx‖ ^ 2 =
        (∑ idx : ModeIdx M_keep,
          z' * ((((2537 / 169 : ℝ) - (29 / 25) * z') * (waveSq k idx.1.1 - z') /
            ((4 / 25) * z' * ((2537 / 169 : ℝ) - waveSq k idx.1.1))) * ‖y.ofLp idx‖ ^ 2)) -
        z' * (f * ‖y‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hzp : z' ≠ 0 := ne_of_gt hz'_pos
      simp only [AL]; field_simp
    linarith
  have hhs := hs_block_expansion w f z' (by rw [fourierCoeff_zero, hf_eq])
    k hk hk0 M_keep AL βm hβm_pos U 6 hU_dim hU_ineq
  refine hhs.trans (le_of_eq ?_)
  have hdiag_eq :
      ∑ m ∈ M_keep, 2 * (1 - βm m * AL m) ^ 2 =
      ∑ g ∈ modesKeepLNat.toFinset,
        2 * (1 - βg g * (((2537 / 169 : ℝ) - (29 / 25) * z') *
          ((dScaledLNat g : ℝ) / 169 - z') /
          ((4 / 25) * ((2537 / 169 : ℝ) - (dScaledLNat g : ℝ) / 169)) - z' * f)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun g _ => mOf kL_cart σ (natTripleToMode g)) ?_ ?_ ?_ ?_
    · intro g hg; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, List.mem_toFinset.mp hg, rfl⟩)
    · intro g₁ h1 g₂ h2 heq
      exact hmOf_keep_inj g₁ (List.mem_toFinset.mp h1) g₂ (List.mem_toFinset.mp h2) heq
    · intro m hm; rw [hMkeep] at hm
      rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
      exact ⟨g, List.mem_toFinset.mpr hg, rfl⟩
    · intro g hg
      have hgm := List.mem_toFinset.mp hg
      rw [hβm_eq g hgm]
      simp only [AL, k, waveSq_mOf_kL σ g (modesKeepL_props.1 g hgm).1]
  have hoff_eq :
      ∑ m₁ ∈ M_keep, ∑ m₂ ∈ M_keep,
        (if m₁ = m₂ then (0 : ℝ)
         else βm m₁ * βm m₂ *
           (1 + (∑ s : Fin 3, wavevecReal k m₁ s * wavevecReal k m₂ s) ^ 2 /
             (waveSq k m₁ * waveSq k m₂)) *
           Complex.normSq (fourierCoeff w (m₁ - m₂))) =
      ∑ g ∈ modesKeepLNat.toFinset, ∑ h ∈ modesKeepLNat.toFinset,
        if g = h then (0 : ℝ)
        else βg g * βg h *
          (1 + (∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) *
                 (kL_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
            ((∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
             (∑ s : Fin 3, (kL_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
          Complex.normSq (fourierCoeff w (mOf kL_cart σ (natTripleToMode g) -
            mOf kL_cart σ (natTripleToMode h))) := by
    symm
    refine Finset.sum_bij (fun g _ => mOf kL_cart σ (natTripleToMode g)) ?_ ?_ ?_ ?_
    · intro g hg; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, List.mem_toFinset.mp hg, rfl⟩)
    · intro g₁ h1 g₂ h2 heq
      exact hmOf_keep_inj g₁ (List.mem_toFinset.mp h1) g₂ (List.mem_toFinset.mp h2) heq
    · intro m hm; rw [hMkeep] at hm
      rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
      exact ⟨g, List.mem_toFinset.mpr hg, rfl⟩
    · intro g hg
      have hgm := List.mem_toFinset.mp hg
      have hevg : isEven (natTripleToMode g) := by
        have := (modesKeepL_props.1 g hgm).1; simp only [isEven, natTripleToMode]; omega
      refine Finset.sum_bij (fun h _ => mOf kL_cart σ (natTripleToMode h)) ?_ ?_ ?_ ?_
      · intro h hh; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, List.mem_toFinset.mp hh, rfl⟩)
      · intro h₁ h1 h₂ h2 heq
        exact hmOf_keep_inj h₁ (List.mem_toFinset.mp h1) h₂ (List.mem_toFinset.mp h2) heq
      · intro m hm; rw [hMkeep] at hm
        rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨h, hh, rfl⟩
        exact ⟨h, List.mem_toFinset.mpr hh, rfl⟩
      · intro h hh
        have hhm := List.mem_toFinset.mp hh
        have hevh : isEven (natTripleToMode h) := by
          have := (modesKeepL_props.1 h hhm).1; simp only [isEven, natTripleToMode]; omega
        by_cases hgh : g = h
        · subst hgh; simp
        · have hne : mOf kL_cart σ (natTripleToMode g) ≠ mOf kL_cart σ (natTripleToMode h) :=
            fun heq => hgh (hmOf_keep_inj g hgm h hhm heq)
          simp only [hgh, hne, ↓reduceIte, hβm_eq g hgm, hβm_eq h hhm, k,
            wavevecReal_mOf kL_cart σ hevg, wavevecReal_mOf kL_cart σ hevh,
            waveSq_mOf kL_cart σ hevg, waveSq_mOf kL_cart σ hevh, actR_dot]
  rw [hdiag_eq, hoff_eq]

lemma lower_test_contradiction
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hε_eq : ∀ᵐ x ∂volume.restrict unitCell, ε x = 1 + (4 / 25 : ℝ) * w x)
    (f : ℝ) (hf_eq : f = ∫ x in unitCell, w x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hlower : ∀ k ∈ reciprocalCell, k ≠ 0 →
      minMax ε k 136 ≤ (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f) : False := by
  set z : ℝ := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
  have hz_def : z = (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f := rfl
  let βg (g : ℕ × ℕ × ℕ) : ℝ :=
    ((1 - f) * ((bL (dScaledLNat g)).1 : ℝ) + f * ((bL (dScaledLNat g)).2 : ℝ)) / 1000000
  let offSum (σ : B3) : ℝ :=
    ∑ g ∈ modesKeepLNat.toFinset, ∑ h ∈ modesKeepLNat.toFinset,
      if g = h then (0 : ℝ)
      else βg g * βg h *
        (1 + (∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) *
               (kL_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
          ((∑ s : Fin 3, (kL_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
           (∑ s : Fin 3, (kL_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
        Complex.normSq (fourierCoeff w (mOf kL_cart σ (natTripleToMode g) -
          mOf kL_cart σ (natTripleToMode h)))
  let diagSum (z' : ℝ) : ℝ :=
    ∑ g ∈ modesKeepLNat.toFinset,
      2 * (1 - βg g * (((2537 / 169 : ℝ) - (29 / 25) * z') *
        ((dScaledLNat g : ℝ) / 169 - z') /
        ((4 / 25) * ((2537 / 169 : ℝ) - (dScaledLNat g : ℝ) / 169)) - z' * f)) ^ 2
  have hsingle : ∀ σ : B3, (6 : ℝ) ≤ diagSum z + z ^ 2 * offSum σ := by
    intro σ
    let G : ℝ → ℝ := fun z' => diagSum z' + z' ^ 2 * offSum σ
    have hcont : Continuous G := by
      refine (continuous_finsetSum _ fun g _ => ?_).add ((continuous_pow 2).mul continuous_const)
      refine continuous_const.mul (Continuous.pow ?_ 2)
      exact continuous_const.sub (continuous_const.mul
        (((((continuous_const.sub (continuous_const.mul continuous_id)).mul
          (continuous_const.sub continuous_id)).div_const _).sub
          (continuous_id.mul continuous_const))))
    by_contra hlt; push Not at hlt
    have heps : 0 < 6 - G z := by linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (6 - G z) heps
    set δ : ℝ := min (1 / 20) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hδ_small : δ ≤ 1 / 20 := min_le_left _ _
    have hclose := hδ₀ (show dist (z + δ) z < δ₀ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt)
    rw [Real.dist_eq, abs_lt] at hclose
    have hG_lt6 : G (z + δ) < 6 := by linarith [hclose.2]
    have hmin_le : minMax ε (kRed kL_cart σ) 136 ≤ z :=
      hlower _ (kRed_mem_reciprocalCell kL_cart σ) (kRed_ne_zero_of_nonint kL_nonint σ)
    have hge6 := lower_single_sigma_delta hε w hwm hw0 hw1 hε_eq f hf_eq hf0 hf1 σ (z + δ)
      (by linarith [hz_def]) (by linarith [hz_def]) (by linarith)
    linarith
  have havg : (6 : ℝ) ≤ diagSum z + z ^ 2 * ((1 / 48 : ℝ) * ∑ σ : B3, offSum σ) := by
    have hsum : ∑ _σ : B3, (6 : ℝ) ≤ ∑ σ : B3, (diagSum z + z ^ 2 * offSum σ) :=
      Finset.sum_le_sum fun σ _ => hsingle σ
    simp only [Finset.sum_const, Finset.card_univ, card_B3, nsmul_eq_mul, Nat.cast_ofNat,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hoff_le := average_over_B3_le modesKeepLNat orbitRepsL modes_props_ok.2.2.2.1
    13 4 4 3 52 (by norm_num) (by norm_num) kL_cart
    (by simp [kL_cart]) (by simp [kL_cart]) (by simp [kL_cart])
    bL 215000 371000 162000
    (fun g hg => (modesKeepL_props.1 g hg).1)
    (fun g hg => (modesKeepL_props.1 g hg).2.1)
    modesKeepL_props.2 lower_all_in_reps lower_orbits_all_ok
    w hwm hw0 hw1 f hf_eq hf0 hf1
  dsimp only at hoff_le
  have hdiag_eq : diagSum z =
      let s := (2537 / 169 : ℝ)
      let K := (29 / 25 : ℝ)
      let g0 := (4 / 25 : ℝ)
      let shell (m cnt b0 b1 : ℝ) : ℝ :=
        let d := m / 169
        let beta := ((1 - f) * b0 + f * b1) / 1000000
        let A := (s - K * z) * (d - z) / (g0 * (s - d)) - z * f
        2 * cnt * (1 - beta * A) ^ 2
      shell 1757 2 648341 506385 + shell 1809 4 264066 294402 + shell 1835 2 209019 199956 +
      shell 1861 4 182153 154588 + shell 1913 2 132492 98608 + shell 1939 2 113020 80969 +
      shell 1965 4 95134 67131 + shell 2043 2 63521 42309 + shell 2069 4 54400 36492 +
      shell 2121 2 41851 27729 + shell 2147 4 37793 24300 + shell 2225 4 25983 16256 +
      shell 2277 2 19603 12174 + shell 2329 5 14350 8840 + shell 2355 2 12085 7403 +
      shell 2381 2 9950 6079 + shell 2433 3 6142 3737 + shell 2459 3 4439 2697 +
      shell 2485 4 2863 1733 := by
    have hsh := sum_by_shells modesKeepLNat modes_props_ok.2.2.2.1 dScaledLNat shellsL
      shellsL_check.1 shellsL_check.2.1 shellsL_check.2.2
      (fun m => 2 * (1 - (((1 - f) * ((bL m).1 : ℝ) + f * ((bL m).2 : ℝ)) / 1000000) *
        (((2537 / 169 : ℝ) - (29 / 25) * z) * ((m : ℝ) / 169 - z) /
          ((4 / 25) * ((2537 / 169 : ℝ) - (m : ℝ) / 169)) - z * f)) ^ 2)
    change ∑ g ∈ modesKeepLNat.toFinset, _ = _
    rw [hsh]
    simp only [shellsL, bL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring
  have hpoly_pos := polyLower_pos f hf0 hf1
  unfold polyLower at hpoly_pos
  have hcomb : (6 : ℝ) ≤ diagSum z + z ^ 2 * (f * (1 - f) *
      (((215000 : ℝ) / 1000000) * (1 - f) ^ 2 + ((371000 : ℝ) / 1000000) * (1 - f) * f +
        ((162000 : ℝ) / 1000000) * f ^ 2)) :=
    havg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hoff_le (sq_nonneg z)))
  rw [hdiag_eq] at hcomb
  dsimp only [z] at hcomb
  linarith

/-! ## 5. Upper Test at `k_U = (2/5, 2/5, 2/5)` -/

def kU_cart : Fin 3 → ℝ := fun _ => 2 / 5

lemma kU_nonint : ¬ ∀ i : Fin 3, ∃ n : ℤ, kU_cart i = n := by
  intro h
  rcases h 0 with ⟨n, hn⟩
  simp only [kU_cart] at hn
  have h1 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : (n : ℝ) < 1 := by linarith
  have h1z : (0 : ℤ) < n := by exact_mod_cast h1
  have h2z : n < 1 := by exact_mod_cast h2
  omega

lemma waveSq_mOf_kU (σ : B3) (g : ℕ × ℕ × ℕ) (hg : (g.1 + g.2.1 + g.2.2) % 2 = 0) :
    waveSq (kRed kU_cart σ) (mOf kU_cart σ (natTripleToMode g)) = (dScaledUNat g : ℝ) / 25 := by
  have hev : isEven (natTripleToMode g) := by simp only [isEven, natTripleToMode]; omega
  rw [waveSq_mOf kU_cart σ hev, Fin.sum_univ_three]
  simp only [kU_cart, natTripleToMode, dScaledUNat]
  push_cast
  simp_rw [← sq, absDiffNat_cast_sq]
  push_cast
  ring

lemma upper_single_sigma
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hchord : ∀ᵐ x ∂volume.restrict unitCell,
      (ε x)⁻¹ ≤ (25 / 29 : ℝ) * (1 + (4 / 25 : ℝ) * (1 - w x)))
    (f : ℝ) (hf_eq : f = ∫ x in unitCell, w x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (σ : B3)
    (hminMax : (2003 / 1997 : ℝ) ^ 2 * ((1991 / 200 : ℝ) - (27 / 25 : ℝ) * f) <
      minMax ε (kRed kU_cart σ) 137) :
    let z : ℝ := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
    let Z : ℝ := (2003 / 1997 : ℝ) ^ 2 * z
    let βg (g : ℕ × ℕ × ℕ) : ℝ :=
      ((1 - f) * ((bU (dScaledUNat g)).1 : ℝ) + f * ((bU (dScaledUNat g)).2 : ℝ)) / 1000000
    (6 : ℝ) ≤
      (∑ g ∈ modesKeepUNat.toFinset,
        2 * (1 - βg g * ((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - (dScaledUNat g : ℝ) / 25) /
          ((4 / 25 : ℝ) * ((dScaledUNat g : ℝ) / 25 - (162 / 25 : ℝ))) - Z * (1 - f))) ^ 2) +
      Z ^ 2 * ∑ g ∈ modesKeepUNat.toFinset, ∑ h ∈ modesKeepUNat.toFinset,
        if g = h then (0 : ℝ)
        else βg g * βg h *
          (1 + (∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) *
                 (kU_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
            ((∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
             (∑ s : Fin 3, (kU_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
          Complex.normSq (fourierCoeff w (mOf kU_cart σ (natTripleToMode g) -
            mOf kU_cart σ (natTripleToMode h))) := by
  intro z Z βg
  have hz_def : z = (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f := rfl
  have hZ_def : Z = (2003 / 1997 : ℝ) ^ 2 * z := rfl
  set k := kRed kU_cart σ
  have hk : k ∈ reciprocalCell := kRed_mem_reciprocalCell kU_cart σ
  have hk0 : k ≠ 0 := kRed_ne_zero_of_nonint kU_nonint σ
  have hZ_lo : (1775 / 200 : ℝ) * (2003 / 1997 : ℝ) ^ 2 ≤ Z := by
    have hz_lo : (1775 / 200 : ℝ) ≤ z := by linarith [hz_def]
    nlinarith [hZ_def]
  have hZ_pos : 0 < Z := by linarith
  have hKZ_gt : (242 / 25 : ℝ) < (29 / 25 : ℝ) * Z := by linarith
  have hZ_gt_s : (162 / 25 : ℝ) < Z := by linarith
  obtain ⟨M_trial, hMtrial⟩ : ∃ M : Finset Mode,
      M = (modesTrialUNat.map (fun g => mOf kU_cart σ (natTripleToMode g))).toFinset := ⟨_, rfl⟩
  obtain ⟨M_keep, hMkeep⟩ : ∃ M : Finset Mode,
      M = (modesKeepUNat.map (fun g => mOf kU_cart σ (natTripleToMode g))).toFinset := ⟨_, rfl⟩
  have hmOf_trial_inj : ∀ g₁ ∈ modesTrialUNat, ∀ g₂ ∈ modesTrialUNat,
      mOf kU_cart σ (natTripleToMode g₁) = mOf kU_cart σ (natTripleToMode g₂) → g₁ = g₂ := by
    intro g₁ h1 g₂ h2 heq
    have he1 : isEven (natTripleToMode g₁) := by
      have := (modesKeepU_props.2.1 g₁ h1).1; simp only [isEven, natTripleToMode]; omega
    have he2 : isEven (natTripleToMode g₂) := by
      have := (modesKeepU_props.2.1 g₂ h2).1; simp only [isEven, natTripleToMode]; omega
    exact natTripleToMode_inj (mOf_inj kU_cart σ he1 he2 heq)
  have hMtrial_card : M_trial.card = 71 := by
    rw [hMtrial]
    have hnd : (modesTrialUNat.map (fun g => mOf kU_cart σ (natTripleToMode g))).Nodup :=
      modes_props_ok.2.2.2.2.2.1.map_on hmOf_trial_inj
    rw [List.toFinset_card_of_nodup hnd, List.length_map, modes_props_ok.2.2.2.2.1]
  have hsub_keep_trial : M_keep ⊆ M_trial := by
    rw [hMkeep, hMtrial]
    intro m hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, modesKeepU_sub_trialU g hg, rfl⟩)
  have htrial_bounds : ∀ m ∈ M_trial, 0 < waveSq k m ∧ waveSq k m ≤ 242 / 25 := by
    intro m hm; rw [hMtrial] at hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    rw [waveSq_mOf_kU σ g (modesKeepU_props.2.1 g hg).1]
    have hpos : 0 < dScaledUNat g := (modesKeepU_props.2.1 g hg).2
    have hle : dScaledUNat g ≤ 242 := modesTrialU_le g hg
    have hp' : (0 : ℝ) < (dScaledUNat g : ℝ) := Nat.cast_pos.mpr hpos
    have hle' : (dScaledUNat g : ℝ) ≤ 242 := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩
  have hkeep_gt : ∀ m ∈ M_keep, (162 / 25 : ℝ) < waveSq k m := by
    intro m hm; rw [hMkeep] at hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    rw [waveSq_mOf_kU σ g (modesKeepU_props.1 g hg).1]
    have hgt : 162 < dScaledUNat g := modesKeepU_gt g hg
    have : (162 : ℝ) < (dScaledUNat g : ℝ) := by exact_mod_cast hgt
    linarith
  have hnotkeep_le : ∀ m ∈ M_trial, m ∉ M_keep → waveSq k m ≤ 162 / 25 := by
    intro m hm hnotK; rw [hMtrial] at hm; rw [hMkeep] at hnotK
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    have hnotKg : g ∉ modesKeepUNat := fun hmem =>
      hnotK (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hmem, rfl⟩))
    have hle : dScaledUNat g ≤ 162 := modesTrialU_notKeep_le g hg hnotKg
    rw [waveSq_mOf_kU σ g (modesKeepU_props.2.1 g hg).1]
    have : (dScaledUNat g : ℝ) ≤ 162 := by exact_mod_cast hle
    linarith
  let v : Coordinates → ℝ := fun pt => 1 - w pt
  have hvm : AEMeasurable v (volume.restrict unitCell) := aemeasurable_const.sub hwm
  have hv0 : ∀ pt, 0 ≤ v pt := fun pt => by simp only [v]; linarith [hw1 pt]
  have hv1 : ∀ pt, v pt ≤ 1 := fun pt => by simp only [v]; linarith [hw0 pt]
  have hv_bar : fourierCoeff v 0 = ((1 - f : ℝ) : ℂ) := by
    rw [fourierCoeff_zero]
    congr 1
    have hint1 : IntegrableOn (fun _ : Coordinates => (1 : ℝ)) unitCell :=
      integrableOn_continuous continuous_const
    have hintw : IntegrableOn w unitCell :=
      integrableOn_of_bound_unitCell hwm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun pt => by rw [Real.norm_of_nonneg (hw0 pt)]; exact hw1 pt)
    have hI1 : ∫ _pt in unitCell, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCell, ENNReal.toReal_one]
    rw [integral_sub hint1 hintw, hI1, ← hf_eq]
  obtain ⟨U, hU_dim, hU_raw⟩ := upper_subspace_curl hε v hvm hv0 hv1 hchord
    k hk hk0 M_trial M_keep hMtrial_card hsub_keep_trial
    htrial_bounds hkeep_gt hnotkeep_le Z hZ_pos hKZ_gt hZ_gt_s hminMax
  let AU (m : Mode) : ℝ :=
    (Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - waveSq k m) /
      ((4 / 25 : ℝ) * (waveSq k m - (162 / 25 : ℝ))) - Z * (1 - f)
  let βm (m : Mode) : ℝ :=
    if h : ∃ g ∈ modesKeepUNat, mOf kU_cart σ (natTripleToMode g) = m then βg h.choose else 1
  have hmOf_keep_inj : ∀ g₁ ∈ modesKeepUNat, ∀ g₂ ∈ modesKeepUNat,
      mOf kU_cart σ (natTripleToMode g₁) = mOf kU_cart σ (natTripleToMode g₂) → g₁ = g₂ := by
    intro g₁ h1 g₂ h2 heq
    have he1 : isEven (natTripleToMode g₁) := by
      have := (modesKeepU_props.1 g₁ h1).1; simp only [isEven, natTripleToMode]; omega
    have he2 : isEven (natTripleToMode g₂) := by
      have := (modesKeepU_props.1 g₂ h2).1; simp only [isEven, natTripleToMode]; omega
    exact natTripleToMode_inj (mOf_inj kU_cart σ he1 he2 heq)
  have hβm_eq : ∀ g ∈ modesKeepUNat, βm (mOf kU_cart σ (natTripleToMode g)) = βg g := by
    intro g hg
    have hex : ∃ g' ∈ modesKeepUNat, mOf kU_cart σ (natTripleToMode g') = mOf kU_cart σ (natTripleToMode g) :=
      ⟨g, hg, rfl⟩
    simp only [βm, hex, ↓reduceDIte]
    rw [hmOf_keep_inj hex.choose hex.choose_spec.1 g hg hex.choose_spec.2]
  have hβm_pos : ∀ m ∈ M_keep, 0 < βm m := by
    intro m hm; rw [hMkeep] at hm
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
    rw [hβm_eq g hg]
    have hp := modesKeepU_props.1 g hg
    have hb1 : (0 : ℝ) < ((bU (dScaledUNat g)).1 : ℝ) := Nat.cast_pos.mpr hp.2.2.1
    have hb2 : (0 : ℝ) < ((bU (dScaledUNat g)).2 : ℝ) := Nat.cast_pos.mpr hp.2.2.2
    simp only [βg]
    have hnum : 0 < (1 - f) * ((bU (dScaledUNat g)).1 : ℝ) + f * ((bU (dScaledUNat g)).2 : ℝ) := by
      by_cases hf : f ≤ 1 / 2
      · have : 0 < 1 - f := by linarith
        nlinarith
      · have : 0 < f := by linarith
        nlinarith
    linarith
  have hU_ineq : ∀ y ∈ U,
      ∑ idx : ModeIdx M_keep, AU idx.1.1 * ‖y.ofLp idx‖ ^ 2 ≤
        Z * ((⟪y, multOp v k hk hk0 M_keep y⟫_ℂ).re - (1 - f) * ‖y‖ ^ 2) := by
    intro y hy
    have hmul := mul_le_mul_of_nonneg_left (hU_raw y hy) (le_of_lt hZ_pos)
    rw [Finset.mul_sum] at hmul
    have hrew : ∑ idx : ModeIdx M_keep, AU idx.1.1 * ‖y.ofLp idx‖ ^ 2 =
        (∑ idx : ModeIdx M_keep,
          Z * (((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - waveSq k idx.1.1) /
            ((4 / 25 : ℝ) * Z * (waveSq k idx.1.1 - (162 / 25 : ℝ)))) * ‖y.ofLp idx‖ ^ 2)) -
        Z * ((1 - f) * ‖y‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hZp : Z ≠ 0 := ne_of_gt hZ_pos
      simp only [AU]; field_simp
    linarith
  have hhs := hs_block_expansion v (1 - f) Z hv_bar k hk hk0 M_keep AU βm hβm_pos U 6 hU_dim hU_ineq
  refine hhs.trans (le_of_eq ?_)
  have hdiag_eq :
      ∑ m ∈ M_keep, 2 * (1 - βm m * AU m) ^ 2 =
      ∑ g ∈ modesKeepUNat.toFinset,
        2 * (1 - βg g * ((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - (dScaledUNat g : ℝ) / 25) /
          ((4 / 25 : ℝ) * ((dScaledUNat g : ℝ) / 25 - (162 / 25 : ℝ))) - Z * (1 - f))) ^ 2 := by
    symm
    refine Finset.sum_bij (fun g _ => mOf kU_cart σ (natTripleToMode g)) ?_ ?_ ?_ ?_
    · intro g hg; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, List.mem_toFinset.mp hg, rfl⟩)
    · intro g₁ h1 g₂ h2 heq
      exact hmOf_keep_inj g₁ (List.mem_toFinset.mp h1) g₂ (List.mem_toFinset.mp h2) heq
    · intro m hm; rw [hMkeep] at hm
      rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
      exact ⟨g, List.mem_toFinset.mpr hg, rfl⟩
    · intro g hg
      have hgm := List.mem_toFinset.mp hg
      rw [hβm_eq g hgm]
      simp only [AU, k, waveSq_mOf_kU σ g (modesKeepU_props.1 g hgm).1]
  have hoff_eq :
      ∑ m₁ ∈ M_keep, ∑ m₂ ∈ M_keep,
        (if m₁ = m₂ then (0 : ℝ)
         else βm m₁ * βm m₂ *
           (1 + (∑ s : Fin 3, wavevecReal k m₁ s * wavevecReal k m₂ s) ^ 2 /
             (waveSq k m₁ * waveSq k m₂)) *
           Complex.normSq (fourierCoeff v (m₁ - m₂))) =
      ∑ g ∈ modesKeepUNat.toFinset, ∑ h ∈ modesKeepUNat.toFinset,
        if g = h then (0 : ℝ)
        else βg g * βg h *
          (1 + (∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) *
                 (kU_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
            ((∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
             (∑ s : Fin 3, (kU_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
          Complex.normSq (fourierCoeff w (mOf kU_cart σ (natTripleToMode g) -
            mOf kU_cart σ (natTripleToMode h))) := by
    symm
    refine Finset.sum_bij (fun g _ => mOf kU_cart σ (natTripleToMode g)) ?_ ?_ ?_ ?_
    · intro g hg; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, List.mem_toFinset.mp hg, rfl⟩)
    · intro g₁ h1 g₂ h2 heq
      exact hmOf_keep_inj g₁ (List.mem_toFinset.mp h1) g₂ (List.mem_toFinset.mp h2) heq
    · intro m hm; rw [hMkeep] at hm
      rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨g, hg, rfl⟩
      exact ⟨g, List.mem_toFinset.mpr hg, rfl⟩
    · intro g hg
      have hgm := List.mem_toFinset.mp hg
      have hevg : isEven (natTripleToMode g) := by
        have := (modesKeepU_props.1 g hgm).1; simp only [isEven, natTripleToMode]; omega
      refine Finset.sum_bij (fun h _ => mOf kU_cart σ (natTripleToMode h)) ?_ ?_ ?_ ?_
      · intro h hh; rw [hMkeep]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, List.mem_toFinset.mp hh, rfl⟩)
      · intro h₁ h1 h₂ h2 heq
        exact hmOf_keep_inj h₁ (List.mem_toFinset.mp h1) h₂ (List.mem_toFinset.mp h2) heq
      · intro m hm; rw [hMkeep] at hm
        rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨h, hh, rfl⟩
        exact ⟨h, List.mem_toFinset.mpr hh, rfl⟩
      · intro h hh
        have hhm := List.mem_toFinset.mp hh
        have hevh : isEven (natTripleToMode h) := by
          have := (modesKeepU_props.1 h hhm).1; simp only [isEven, natTripleToMode]; omega
        by_cases hgh : g = h
        · subst hgh; simp
        · have hne : mOf kU_cart σ (natTripleToMode g) ≠ mOf kU_cart σ (natTripleToMode h) :=
            fun heq => hgh (hmOf_keep_inj g hgm h hhm heq)
          have hsub_ne : mOf kU_cart σ (natTripleToMode g) - mOf kU_cart σ (natTripleToMode h) ≠ 0 :=
            sub_ne_zero.mpr hne
          have hfc : Complex.normSq (fourierCoeff v
              (mOf kU_cart σ (natTripleToMode g) - mOf kU_cart σ (natTripleToMode h))) =
            Complex.normSq (fourierCoeff w
              (mOf kU_cart σ (natTripleToMode g) - mOf kU_cart σ (natTripleToMode h))) := by
            rw [fourierCoeff_one_sub w hwm hw0 hw1 hsub_ne, Complex.normSq_neg]
          simp only [hgh, hne, ↓reduceIte, hβm_eq g hgm, hβm_eq h hhm, k,
            wavevecReal_mOf kU_cart σ hevg, wavevecReal_mOf kU_cart σ hevh,
            waveSq_mOf kU_cart σ hevg, waveSq_mOf kU_cart σ hevh, actR_dot, hfc]
  rw [hdiag_eq, hoff_eq]

lemma upper_test_contradiction
    {ε : Coordinates → ℝ} {c : ℝ} (hε : PermittivityWithin ε c)
    (w : Coordinates → ℝ) (hwm : AEMeasurable w (volume.restrict unitCell))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hchord : ∀ᵐ x ∂volume.restrict unitCell,
      (ε x)⁻¹ ≤ (25 / 29 : ℝ) * (1 + (4 / 25 : ℝ) * (1 - w x)))
    (f : ℝ) (hf_eq : f = ∫ x in unitCell, w x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hupper : ∀ k ∈ reciprocalCell, k ≠ 0 →
      (2003 / 1997 : ℝ) ^ 2 * ((1991 / 200 : ℝ) - (27 / 25 : ℝ) * f) < minMax ε k 137) : False := by
  set z : ℝ := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
  set Z : ℝ := (2003 / 1997 : ℝ) ^ 2 * z
  let βg (g : ℕ × ℕ × ℕ) : ℝ :=
    ((1 - f) * ((bU (dScaledUNat g)).1 : ℝ) + f * ((bU (dScaledUNat g)).2 : ℝ)) / 1000000
  let offSum (σ : B3) : ℝ :=
    ∑ g ∈ modesKeepUNat.toFinset, ∑ h ∈ modesKeepUNat.toFinset,
      if g = h then (0 : ℝ)
      else βg g * βg h *
        (1 + (∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) *
               (kU_cart s + (natTripleToMode h s : ℝ))) ^ 2 /
          ((∑ s : Fin 3, (kU_cart s + (natTripleToMode g s : ℝ)) ^ 2) *
           (∑ s : Fin 3, (kU_cart s + (natTripleToMode h s : ℝ)) ^ 2))) *
        Complex.normSq (fourierCoeff w (mOf kU_cart σ (natTripleToMode g) -
          mOf kU_cart σ (natTripleToMode h)))
  let diagSum : ℝ :=
    ∑ g ∈ modesKeepUNat.toFinset,
      2 * (1 - βg g * ((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - (dScaledUNat g : ℝ) / 25) /
        ((4 / 25 : ℝ) * ((dScaledUNat g : ℝ) / 25 - (162 / 25 : ℝ))) - Z * (1 - f))) ^ 2
  have hsingle : ∀ σ : B3, (6 : ℝ) ≤ diagSum + Z ^ 2 * offSum σ := fun σ =>
    upper_single_sigma hε w hwm hw0 hw1 hchord f hf_eq hf0 hf1 σ
      (hupper _ (kRed_mem_reciprocalCell kU_cart σ) (kRed_ne_zero_of_nonint kU_nonint σ))
  have havg : (6 : ℝ) ≤ diagSum + Z ^ 2 * ((1 / 48 : ℝ) * ∑ σ : B3, offSum σ) := by
    have hsum : ∑ _σ : B3, (6 : ℝ) ≤ ∑ σ : B3, (diagSum + Z ^ 2 * offSum σ) :=
      Finset.sum_le_sum fun σ _ => hsingle σ
    simp only [Finset.sum_const, Finset.card_univ, card_B3, nsmul_eq_mul, Nat.cast_ofNat,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hoff_le := average_over_B3_le modesKeepUNat orbitRepsU modes_props_ok.2.2.2.2.2.2.2
    5 2 2 2 20 (by norm_num) (by norm_num) kU_cart
    (by simp [kU_cart]) (by simp [kU_cart]) (by simp [kU_cart])
    bU 166000 385000 228000
    (fun g hg => (modesKeepU_props.1 g hg).1)
    (fun g hg => (modesKeepU_props.1 g hg).2.1)
    modesKeepU_props.2.2 upper_all_in_reps upper_orbits_ok
    w hwm hw0 hw1 f hf_eq hf0 hf1
  dsimp only at hoff_le
  have hdiag_eq : diagSum =
      let s := (162 / 25 : ℝ)
      let K := (29 / 25 : ℝ)
      let g0 := (4 / 25 : ℝ)
      let shell (m cnt b0 b1 : ℝ) : ℝ :=
        let d := m / 25
        let beta := ((1 - f) * b0 + f * b1) / 1000000
        let A := (Z - s) * (K * Z - d) / (g0 * (d - s)) - Z * (1 - f)
        2 * cnt * (1 - beta * A) ^ 2
      shell 182 6 8344 15904 + shell 192 1 14290 26217 + shell 202 6 24112 43956 +
      shell 212 6 38507 67305 + shell 222 6 63725 103862 + shell 242 9 231097 254873 := by
    have hsh := sum_by_shells modesKeepUNat modes_props_ok.2.2.2.2.2.2.2 dScaledUNat shellsU
      shellsU_check.1 shellsU_check.2.1 shellsU_check.2.2
      (fun m => 2 * (1 - (((1 - f) * ((bU m).1 : ℝ) + f * ((bU m).2 : ℝ)) / 1000000) *
        ((Z - (162 / 25 : ℝ)) * ((29 / 25 : ℝ) * Z - (m : ℝ) / 25) /
          ((4 / 25 : ℝ) * ((m : ℝ) / 25 - (162 / 25 : ℝ))) - Z * (1 - f))) ^ 2)
    change ∑ g ∈ modesKeepUNat.toFinset, _ = _
    rw [hsh]
    simp only [shellsU, bU, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring
  have hpoly_pos := polyUpper_pos f hf0 hf1
  unfold polyUpper at hpoly_pos
  have hcomb : (6 : ℝ) ≤ diagSum + Z ^ 2 * (f * (1 - f) *
      (((166000 : ℝ) / 1000000) * (1 - f) ^ 2 + ((385000 : ℝ) / 1000000) * (1 - f) * f +
        ((228000 : ℝ) / 1000000) * f ^ 2)) :=
    havg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hoff_le (sq_nonneg Z)))
  rw [hdiag_eq] at hcomb
  dsimp only [Z, z] at hcomb
  linarith

end

end PC001936.Main

/-! ## 6. Main Theorem `bcc136_sharper_contrast` -/

open PC001936 in
theorem bcc136_sharper_contrast :
    ∃ bound : ℝ, emptyLatticeBound < bound ∧
      ∀ (ε : Coordinates → ℝ) (c : ℝ), PermittivityWithin ε c →
        HasCompleteGap ε → bound ≤ Real.sqrt c := by
  refine ⟨Real.sqrt (29 / 25), PC001936.EmptyLattice.emptyLatticeBound_lt_target, ?_⟩
  intro ε c hε hgap
  by_contra hlt; push Not at hlt
  have hc_lt : c < 29 / 25 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg c) hlt
    rwa [Real.mul_self_sqrt (by linarith [hε.1]), Real.mul_self_sqrt (by norm_num)] at hsq
  let w : Coordinates → ℝ := fun x => min 1 (max 0 ((ε x - 1) / (4 / 25)))
  have hwm : AEMeasurable w (MeasureTheory.volume.restrict unitCell) :=
    aemeasurable_const.min
      (aemeasurable_const.max ((hε.2.1.sub aemeasurable_const).div_const _))
  have hw0 : ∀ x, 0 ≤ w x := fun x => le_min (by norm_num) (le_max_left _ _)
  have hw1 : ∀ x, w x ≤ 1 := fun x => min_le_left _ _
  have hε_eq : ∀ᵐ x ∂MeasureTheory.volume.restrict unitCell, ε x = 1 + (4 / 25 : ℝ) * w x := by
    filter_upwards [hε.2.2] with x hx
    have hlo : 0 ≤ (ε x - 1) / (4 / 25 : ℝ) := by linarith [hx.1]
    have hhi : (ε x - 1) / (4 / 25 : ℝ) ≤ 1 := by linarith [hx.2, hc_lt]
    simp only [w, max_eq_right hlo, min_eq_right hhi]
    ring
  have hchord : ∀ᵐ x ∂MeasureTheory.volume.restrict unitCell,
      (ε x)⁻¹ ≤ (25 / 29 : ℝ) * (1 + (4 / 25 : ℝ) * (1 - w x)) := by
    filter_upwards [hε.2.2, hε_eq] with x hx hxeq
    have hε_pos : 0 < ε x := by linarith [hx.1]
    have hprod : 0 ≤ ((29 / 25 : ℝ) - ε x) * (ε x - 1) :=
      mul_nonneg (by linarith [hx.2, hc_lt]) (by linarith [hx.1])
    have hw_sub : (4 / 25 : ℝ) * (1 - w x) = (29 / 25 : ℝ) - ε x := by linarith
    rw [hw_sub]
    rw [inv_le_iff_one_le_mul₀' hε_pos]
    nlinarith
  set f : ℝ := ∫ x in unitCell, w x
  have hf0 : 0 ≤ f := MeasureTheory.integral_nonneg hw0
  have hf1 : f ≤ 1 := by
    have hintw : MeasureTheory.IntegrableOn w unitCell :=
      PC001936.Proof.integrableOn_of_bound_unitCell hwm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
    have hint1 : MeasureTheory.IntegrableOn (fun _ : Coordinates => (1 : ℝ)) unitCell :=
      PC001936.Proof.integrableOn_continuous continuous_const
    have hle := MeasureTheory.setIntegral_mono_on hintw hint1 measurableSet_Icc fun x _ => hw1 x
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real,
      PC001936.Proof.volume_unitCell, ENNReal.toReal_one] at hle
    exact hle
  rcases hgap with ⟨lower, upper, hlow_pos, hlu, hrel, hbands⟩
  have hratio : (2003 / 1997 : ℝ) * lower ≤ upper := by
    rw [le_div_iff₀ (by linarith)] at hrel
    linarith
  set z : ℝ := (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f
  have hz_def : z = (1991 / 200 : ℝ) - (27 / 25 : ℝ) * f := rfl
  by_cases hcase : lower ^ 2 ≤ z
  · refine PC001936.Main.lower_test_contradiction hε w hwm hw0 hw1 hε_eq f rfl hf0 hf1 ?_
    intro k hk hk0
    have hb := (hbands k hk).1
    simp only [bandFrequency, hk0, ↓reduceIte] at hb
    by_cases hmm : 0 ≤ minMax ε k 136
    · have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hb
      rw [Real.mul_self_sqrt hmm, ← sq] at hsq
      linarith [hz_def]
    · push Not at hmm
      have : 0 ≤ lower ^ 2 := sq_nonneg lower
      linarith [hz_def]
  · push Not at hcase
    refine PC001936.Main.upper_test_contradiction hε w hwm hw0 hw1 hchord f rfl hf0 hf1 ?_
    intro k hk hk0
    have hb := (hbands k hk).2
    simp only [bandFrequency, hk0, ↓reduceIte] at hb
    have hup_pos : 0 < upper := by linarith
    have hsq : upper ^ 2 ≤ minMax ε k 137 := by
      have hmm : 0 ≤ minMax ε k 137 := by
        by_contra hneg; push Not at hneg
        have : Real.sqrt (minMax ε k 137) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg)
        linarith
      have h1 := mul_self_le_mul_self (le_of_lt hup_pos) hb
      rwa [Real.mul_self_sqrt hmm, ← sq] at h1
    have hZ_lt : (2003 / 1997 : ℝ) ^ 2 * z < upper ^ 2 := by
      have h1 : (2003 / 1997 : ℝ) ^ 2 * z < ((2003 / 1997 : ℝ) * lower) ^ 2 := by
        have hp : (0 : ℝ) < (2003 / 1997 : ℝ) ^ 2 := by positivity
        nlinarith
      have h2 : ((2003 / 1997 : ℝ) * lower) ^ 2 ≤ upper ^ 2 := by
        nlinarith [hratio, hlow_pos]
      linarith
    linarith [hz_def]
