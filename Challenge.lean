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

open PC001936 in
theorem bcc136_sharper_contrast :
    ∃ bound : ℝ, emptyLatticeBound < bound ∧
      ∀ (ε : Coordinates → ℝ) (c : ℝ), PermittivityWithin ε c →
        HasCompleteGap ε → bound ≤ Real.sqrt c := by sorry
