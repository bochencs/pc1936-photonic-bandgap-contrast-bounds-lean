# PC-1936: Contrast Thresholds for Complete Photonic Band Gaps

This archive contains the complete proof, exact rational Python certificates, and machine-verified Lean 4.35.0 formalization for layout-uniform refractive-index contrast lower bounds on complete photonic band gaps in two-dimensional square and three-dimensional body-centred cubic (BCC) lattices.

## Main Results

1. **Theorem 1 (2D square lattice, shared first TE/TM gap).**
   For any measurable periodic permittivity $1 \le \varepsilon \le K$ ($\rho = \sqrt{K}$) with a common first gap of TE and TM of frequency ratio at least $R = (2+\delta)/(2-\delta)$,
   $$\frac{4\rho + 6 - 2\rho^2 + 16(R^2 - 1)}{8(\rho^2 - 1)} < \frac{20981}{100000}.$$
   In particular, $\rho > 2.087$ for any positive shared first gap (empty-lattice bound $\sqrt{2}$).

2. **Theorem 2 (3D BCC lattice, complete Maxwell gap after band 136).**
   With $R_* = 2003/1997$ (corresponding to fractional gap width $\delta = 0.003$), any complete transverse Maxwell gap after band 136 requires
   $$K > \begin{cases} \big(115 + (R^2 - 1)/(R_*^2 - 1)\big)/100, & 1 < R \le R_*, \\ (29/25)(R/R_*)^2, & R \ge R_*. \end{cases}$$
   In particular, $\rho > \sqrt{23/20}$ for any positive gap and $\rho > \sqrt{29/25} = 1.07703296\ldots$ at $\delta = 0.003$, strictly improving the exact empty-lattice bound $B_0 = (2003/1997)\sqrt{(1809/169)/(242/25)} = 1.05472960\ldots$.

3. **Proposition 1 (General lattice / point-group / band-$j$ orbit-averaged bound).**
   Extends the finite-dimensional resolvent cutoff, Hilbert–Schmidt norm lower bound, and point-group orbit averaging to any 3D reciprocal lattice $\Lambda$, finite orthogonal point group $\mathcal{G}$, and band index $j$.

4. **Lean 4.35.0 Machine-Verified Formalization (`Solution.lean`).**
   Formalizes `PC001936.bcc136_sharper_contrast` against the exact official definitions in `Challenge.lean` (`SHA-256: 9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3`) with explicit bound `Real.sqrt (29 / 25)`. Compiles standalone under Lean 4.35.0 + Mathlib with zero errors, zero warnings, zero `sorry`, only standard axioms `[propext, Classical.choice, Quot.sound]` (no `Lean.ofReduceBool`), and passes `leanchecker --verbose Solution`.

## Scope and Hypotheses

- Permittivity $\varepsilon$ is measurable and satisfies $1 \le \varepsilon \le c$ almost everywhere on the unit cell (normalization $\operatorname{ess\,inf}\varepsilon = 1$ is not required; dividing by $\operatorname{ess\,inf}\varepsilon \ge 1$ preserves the gap ratio $R$ and decreases the contrast upper bound).
- Permeability is constant, and no smoothness, binary-material, or crystallographic symmetry assumptions on $\varepsilon$ are used.

## Files

- `PC1936.tex`, `PC1936.pdf`: Full paper and compiled 10-page PDF.
- `Challenge.lean`: Official problem specification (`namespace PC001936`).
- `Solution.lean`: Complete self-contained Lean 4.35.0 proof of `bcc136_sharper_contrast`.
- `lean_check.log`: Recorded Lean 4.35.0 compilation, signature/axiom check, and `leanchecker --verbose` replay log.
- `check.py`, `checks.txt`: Pure-stdlib deterministic runner and golden output.
- `square_certificate.py`, `empty_lattice.py`, `vector_certificate.py`: Exact integer/rational Python certificates (standard library only).
- `independent.py`, `requirements.txt`: Optional secondary cross-check reading the table directly from `PC1936.tex` using SymPy (`sympy==1.14.0`).
- `SHA256SUMS`: SHA-256 checksums for all files in this directory.

## Offline Reproduction

### 1. Checksums and Python Stdlib Certificates (No Third-Party Packages)
```bash
shasum -a 256 -c SHA256SUMS
python3 -B check.py | diff -u checks.txt -
```

### 2. Optional Secondary SymPy Cross-Check
```bash
python3 -B independent.py
```

### 3. Lean 4.35.0 Formal Verification and Kernel Replay
Inside a Lean 4.35.0 environment with prebuilt Mathlib on `LEAN_PATH`:
```bash
lean -R . -o Solution.olean Solution.lean
leanchecker --verbose Solution
```

### 4. LaTeX PDF Build
```bash
pdflatex -interaction=nonstopmode -halt-on-error PC1936.tex
pdflatex -interaction=nonstopmode -halt-on-error PC1936.tex
```
