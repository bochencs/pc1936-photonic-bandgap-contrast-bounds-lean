- **Problem**: PC-1936 (*Sharper refractive-index contrast bounds for complete vector photonic bandgaps*)
- **Round-1 Audited Directory**: `./` (`P0 = 0, P1 = 3`, `NEEDS_REVISION`)
- **Round-2 Frozen Archive**: `./output/PC1936-verification.zip` (`SHA-256: 9ad976d7a282bb999a8fbe4229978c71ea350694fe93c51f69ad6c0610ea030f`)
- **Official Specification**: `./problem.json`
- **Official Lean Task File**: `Challenge.lean` (`SHA-256: 9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3`)
- **Independent Audit Script**: `./independent_audit_check.py`
- **Final Defect Counts (Round 2)**: **`P0 = 0`**, **`P1 = 0`**
- **Unambiguous Final Verdict**: **`APPROVED`** (see Section 6 for Round-2 Final Re-Audit)

---

## 1. Executive Summary & Grade Calibration

The manuscript `PC1936.tex` (8 pages, `SHA-256` of PDF verified clean) proves two layout-uniform variational lower bounds on the refractive-index contrast $\rho = n_{\max}/n_{\min} = \sqrt{K}$ required for complete photonic band gaps in periodic, lossless, nonmagnetic, isotropic dielectrics with measurable permittivity $1 \le \varepsilon(x) \le K$ a.e.:

1. **2D Square Lattice, First Shared TE/TM Gap (Theorem 1)**:
   For any gap of relative width $\delta \in (0, 2)$ ($R = (2+\delta)/(2-\delta) > 1$) lying between bands $1$ and $2$ of both TE and TM polarizations,
   $$\frac{4\rho + 6 - 2\rho^2 + 16(R^2 - 1)}{8(\rho^2 - 1)} < \frac{20981}{100000}.$$
   In particular, $\rho > 2.087$ ($K > 4.355569$) for any positive shared first gap. This improves the empty-lattice bound $\sqrt{2} \approx 1.41421$ and Denis Titov's existing Grade-B bound $\sqrt{19}/3 \approx 1.45297$ (`physics-commons#398`), increasing the required excess permittivity $K - 1$ by more than a factor of $3$ (from $1.111$ to $3.356$) and coming within $10^{-3}$ of the exact three-harmonic method supremum $\rho_* = 2.0879963\dots$.

2. **3D Body-Centred Cubic (BCC) Lattice, Full-Vector Maxwell Gap After Band 136 (Theorem 2)**:
   With $R_* = 2003/1997$ (corresponding to $\delta = 0.003$), every complete transverse Maxwell gap after band 136 of frequency ratio at least $R > 1$ requires
   $$K > \begin{cases} \big(115 + (R^2 - 1)/(R_*^2 - 1)\big)/100, & 1 < R \le R_*, \\ (29/25)(R/R_*)^2, & R \ge R_*. \end{cases}$$
   In particular, $\rho > \sqrt{23/20} = 1.07238052\dots$ for any positive gap ($\delta > 0$) and $\rho > \sqrt{29/25} = 1.07703296\dots$ ($K > 1.16$) at $\delta = 0.003$. By comparison, the exact empty-lattice bound at $\delta = 0.003$ is certified to be
   $$B_0 = \frac{2003}{1997}\sqrt{\frac{1809/169}{242/25}} = 1.0547296064\dots \quad (B_0^2 = 1.1124545\dots),$$
   and Titov's existing Grade-B bound (`physics-commons#398`) gave only $\sqrt{(B_0^2 - 2^{-180})/(1 - 2^{-180})} \approx B_0 + 2.3 \times 10^{-56}$. Theorem 2 replaces that exponentially small $2^{-180}$ margin with a $+42.3\%$ macroscopic increase in required excess permittivity $K - 1$ (from $0.11245$ to $0.16000$).

- Every mathematical proof step in Sections 1–7 and all four computational scripts pass line-by-line adversarial verification (`P0 = 0`). The variational method (resolvent tail compression + multi-eigenvalue Hilbert–Schmidt trace budget averaged over point-group orbits) directly overcomes the Mahler-measure exponential decay that limited Issue #398 to Grade B.
- However, **`APPROVED` cannot be granted yet** because **`P1 = 3`**:
  1. **`P1-1` (Official Lean 4.35.0 Checker Target Unformalized)**: `problem.json` designates `"verification": "lean"` and `"checker": "checker for a scoped milestone"`, targeting `theorem bcc136_sharper_contrast` in `Challenge.lean`. Currently no `.lean` proof is supplied, so the Physics Commons automated checker will return `{"valid": false}` (as occurred for Issue #398). Formalizing the $t = 1$ slice (`bound = Real.sqrt (29 / 25)`) in Lean 4.35.0 on `remote_build` is completely tractable and avoids all infinite-dimensional PDE spectral theory (Section 3 below).
  2. **`P1-2` (Verification Archive Not Yet Frozen)**: No `PC1936-verification.zip` archive, unified `check.py`, golden `checks.txt`, `SHA256SUMS`, or `requirements.txt` (for `independent.py`'s optional `sympy` import) has been packed yet.
  3. **`P1-3` (Bibliography & Exposition Tightening)**: `PC1936.tex` omits the official posing paper Chao et al. (`arXiv:2109.05667`) and Rechtsman–Torquato (`Phys. Rev. B 80, 155126 (2009)`), leaves the general-lattice / general-band point-group inequality at the end of Section 5 as prose rather than a numbered theorem/proposition, and benefits from two one-sentence clarifications (unnormalized $1 \le \varepsilon \le c$ compatibility and zero-coordinate multiplicity in the orbit-size formula).

Resolving `P1-1`, `P1-2`, and `P1-3` will elevate `PC1936` to **Machine-Verified `APPROVED`**.

---

## 2. Point-by-Point Adversarial Audit

### 2.1 Exact Statement, Quantifiers, and Official `Challenge.lean` Compatibility

We checked `PC1936.tex` line-by-line against `problem.json`, Issue #398, and the official Lean 4.35.0 task specification `Challenge.lean` (`SHA-256: 9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3`):

- **Material class**: Both `problem.json` and `Challenge.lean` (`PermittivityWithin ε c`) allow arbitrary Lebesgue/AE-measurable scalar permittivity $1 \le \varepsilon(x) \le c$ a.e. on the primitive unit cell $[0, 1]^3$, including graded (nonbinary) layouts and arbitrarily fine microstructure, with no symmetry assumed on $\varepsilon$. `PC1936.tex` makes zero regularity, band-limitation, binary-material, or crystallographic-symmetry assumptions on $\varepsilon$.
- **Unnormalized vs. normalized lower permittivity**: `Challenge.lean` assumes $1 \le \varepsilon(x) \le c$ a.e. without requiring $\operatorname{ess\,inf}\varepsilon = 1$, and asks for `bound ≤ Real.sqrt c`. In `PC1936.tex` Section 4, setting $K = 29/25$ at $t = 1$ requires only $1 \le \varepsilon(x) \le K$ a.e. ($0 \le w(x) \le 1$ a.e.). If $1 \le \varepsilon(x) \le c \le 29/25$ a.e., then $1 \le \varepsilon(x) \le 29/25$ a.e., so Theorem 2 directly rules out `HasCompleteGap ε`. Hence every admissible $(\varepsilon, c)$ with a gap of width $\delta \ge 0.003$ satisfies $c > 29/25$, i.e. $\sqrt{29/25} < \sqrt{c}$.
- **Primitive vs. Cartesian BCC coordinates**: `Challenge.lean` defines `unitCell = [0, 1]^3`, `reciprocalCell = [-1/2, 1/2]^3`, and `wavevector k m = ![q₁ + q₂, q₀ + q₂, q₀ + q₁]` where $q = k + m$. This equals $T(k + m)$ in `PC1936.tex` Section 4, mapping $\mathbb{Z}^3$ bijectively onto $\Lambda = \{g \in \mathbb{Z}^3 : g_0 + g_1 + g_2 \text{ even}\}$. For all 48 Cartesian signed permutations $\sigma \in B_3$ of $k_L = (4,4,3)/13$ and $k_U = (2,2,2)/5$, $T^{-1}(\sigma(k))$ reduces modulo $\mathbb{Z}^3$ to a nonzero point $k_\sigma \in [-1/2, 1/2]^3 \setminus \{0\}$.
- **$\Gamma$-point static mode shift (`k = 0`)**: At $k = 0$ and $m = 0$, `wavevector 0 0 = 0`, so `ker(modeDivergence 0 0) = ℂ³` has dimension $3$ rather than $2$, contributing three zero eigenvalues to `minMax`. `Challenge.lean` defines `bandFrequency ε j k = Real.sqrt (minMax ε k (if k = 0 then j + 1 else j))`. For $k \in [-1/2, 1/2]^3 \setminus \{0\}$ and any $m \in \mathbb{Z}^3$, $k + m \neq 0$ (since $[-1/2, 1/2] \cap \mathbb{Z} = \{0\}$), so `wavevector k m ≠ 0` everywhere off $\Gamma$. At $k = 0$, $3 + 2 \times 67 = 137$ transverse modes lie at or below the 68th wavevector value $d_{(68)}(0)$. Thus indices $136 + 1 = 137$ and $137 + 1 = 138$ at $k = 0$ match $d_{(68)}(0)$ and $d_{(69)}(0)$, in exact agreement with Section 7 of `PC1936.tex`.
- **2D Band Index Qualification**: Theorem 1 explicitly specifies that both TE and TM have one band below the shared gap. This matches Titov's 2D setting (`physics-commons#398`) and `problem.json`'s `entry_point` (*"first complete gap in one 2D lattice"*).

### 2.2 Line-by-Line Mathematical Proof Verification

1. **Section 1 (Resolvent Cutoff Lemma & Magnetic-to-Electric Reduction)**:
   - With $T = \sqrt{w} J$ ($J^* J = I$, $0 \le w \le 1$), $T T^* \le I$ on $L^2(\text{cell})$ and $T^* T = W$.
   - Changing variables via $(D - z)^{1/2}$ ($0 < z < \inf_g d_g$) maps an $r$-dimensional nonpositive subspace of $D - z(I + g_0 W)$ onto an $r$-dimensional subspace $\widetilde{U}$ where $\|B u\| \ge \|u\|$ for $B = \sqrt{z g_0} T (D - z)^{-1/2}$.
   - Injectivity of $B|_{\widetilde{U}}$ and Cauchy–Schwarz $\|B^* B u\|\,\|u\| \ge \|B u\|^2 \ge \|B u\|\,\|u\|$ give $\|B^* v\| \ge \|v\|$ on $\dim B(\widetilde{U}) = r$ (and strictly so in the strict-inequality case).
   - Splitting $(D - z)^{-1} \le (s - z)^{-1} I + P_{\mathrm{fin}} H P_{\mathrm{fin}}$ for $H(d) = (d - z)^{-1} - (s - z)^{-1} > 0$ ($d < s$) and using $z g_0 / (s - z) < 1 \iff s > K z$ yields $\|H^{1/2} T_{\mathrm{fin}}^* v\|^2 \ge \big((z g_0)^{-1} - (s - z)^{-1}\big)\|v\|^2$. Applying the same adjoint-image argument to $H^{1/2} T_{\mathrm{fin}}^*$ and transforming by $H^{1/2}$ gives $W_{\mathrm{fin}} - \operatorname{diag} G(d_g) \ge 0$ on dimension $\ge r$, with $G(d) = \frac{(s - K z)(d - z)}{g_0 z (s - d)}$.
   - For $C = J D^{1/2}$ on nonzero modes, $\|\varepsilon^{-1/2} C h\|^2 \le z \|h\|^2$ and Cauchy–Schwarz on $\|h\|^2 = \langle \varepsilon^{-1/2} C h, \varepsilon^{1/2} J D^{-1/2} h \rangle$ produce $\langle (D - z(I + g_0 W)) D^{-1/2} h, D^{-1/2} h \rangle \le 0$ while preserving subspace dimension. Note that $D^{-1/2} h$ lies in the form domain $\mathcal{D}(D^{1/2})$ because $\|D^{1/2}(D^{-1/2} h)\| = \|h\| < \infty$.

2. **Sections 2 & 3 (2D Square Crystal — Theorem 1)**:
   - In units $\lambda = 4\omega^2$ on $[0, 2\pi)^2$, free eigenvalues are $1$ (multiplicity 2) at $X, Y$ and $2$ (multiplicity 4, next shell $s = 10$) at $M$.
   - Two-wave TM Rayleigh–Ritz at $X$ and $Y$ yields $\min_{X,Y} \lambda_2^{\mathrm{TM}} \le \min\big([1 + g_0(f - |\widehat{w}(1,0)|)]^{-1}, [1 + g_0(f - |\widehat{w}(0,1)|)]^{-1}\big) = [1 + g_0(f - r)]^{-1}$ where $r = \min(|\widehat{w}(1,0)|, |\widehat{w}(0,1)|)$.
   - At $M$, the four lowest modes $q \in \{(\pm 1, \pm 1)\}$ have orthogonal gradients for adjacent corners ($q \cdot q' = 0$) and antiparallel gradients for opposite corners. Hence $W_{\mathrm{fin}}$ decomposes into two $2 \times 2$ blocks with spectral radius $f + H$, $H = \max_{\sigma=\pm 1} |\widehat{w}(1, \sigma)|$.
   - Lemma 1 at $z = 1/A$ ($A = R^2[1 + g_0(f - r)] \ge 1$) gives Eq. (5) for $K < 10 A$, and Eq. (5) holds trivially for $K \ge 10 A$ since its right-hand side is $\le 0 \le f + H$. AM–GM ($4A + K/A \ge 4\sqrt{K}$) and $A \ge R^2 + g_0(f - r)$ yield Eq. (6).
   - Reflection $y \mapsto -y$ (if needed) and torus translations reduce $H + 2r - f$ to $\max_\theta \int [\cos x + \cos y + \cos(x + y + \theta) - 1]_+ \, d\mu$. Shifting $y$ at fixed $x$ yields $[b\cos y - a]_+$ with $b = 2|\cos((x+\theta)/2)| \ge 0$ and $a = 1 - \cos x \ge 0$. Because $a \ge 0$, $[b\cos y - a]_+ = \int_0^\infty \mathbf{1}_{a < t}\mathbf{1}_{b\cos y > t}\,dt$. For $\cos y > 0$ and $0 < t < 2\cos y$, $\{a < t\}$ and $\{b\cos y > t\}$ are single circular arcs on $\mathbb{R}/2\pi\mathbb{Z}$ of $\theta$-independent lengths centred at $0$ and $-\theta$, whose overlap is maximized when concentric at $\theta = 0$.
   - Substitution $u = x/2$ yields $I = \frac{4}{\pi^2}\int_0^{\pi/2}\int_0^{\pi/2} [\cos u\cos y - 1 + \cos^2 u]_+ \, dy \, du$. Monotonicity on $[0, \pi/2]^2$, Machin's bound $\pi > 3.14159$, and degree-12 alternating cosine upper bounds on $N = 2048$ intervals establish $I \le 20980586/10^8 < 20981/10^5$. Since $\frac{4\rho + 6 - 2\rho^2}{8(\rho^2 - 1)} = -\frac{1}{4} + \frac{1}{2(\rho - 1)}$ strictly decreases for $\rho > 1$ and equals $\frac{911194}{4342920} = 0.20981137\dots > 0.20981$ at $\rho = 2.087$, Theorem 1 follows.

3. **Sections 4–6 (3D BCC Vector Tests — Theorem 2)**:
   - Truncation argument for $R \ge R_*$: if $1 \le \varepsilon \le K'$ has gap ratio $\ge R \ge R_*$ and $29/25 < K' \le (29/25)(R/R_*)^2$, then $\varepsilon' = \min(\varepsilon, 29/25)$ satisfies $\varepsilon' \le \varepsilon \le (K'/K)\varepsilon'$ ($K = 29/25$), scaling frequencies by factors in $[1, \sqrt{K'/K}]$ and leaving a complete gap after band 136 of ratio $\ge R\sqrt{K/K'} \ge R_*$ at contrast $29/25$, reducing to $t = 1$.
   - Lower test at $k_L = (4,4,3)/13$: omitting 65 wavevectors ($d < 1757/169$, 130 polarizations) leaves $\ge 136 - 130 = 6$ dimensions; retaining $1757/169 \le d < 2537/169$ selects 57 wavevectors. Uniform bounds $8.875 \le z \le 10 < 1757/169$ and $K z \le 11.6 < 2537/169$ verify all cutoff hypotheses on $[0, 1]^2$.
   - Upper test at $k_U = (2,2,2)/5$: trial space of 71 wavevectors ($d \le 242/25$, 142 polarizations) gives $\ge 142 - 136 = 6$ directions with Rayleigh quotient $\ge Z$. Convexity of $u \mapsto u^{-1}$ gives $\varepsilon^{-1} \le K^{-1}[1 + g_0(1 - w)]$, and $v = D^{1/2} h$ yields the reciprocal test $D^{-1} - (K Z)^{-1}[I + g_0(I - W)] \le 0$ on 6 dimensions. Lemma 1 on the 142-dimensional trial space with $d' = 1/d$, $z' = 1/(K Z)$, $s' = 25/162$ ($K Z \ge 10.20625 > 242/25$, $Z \ge 8.875 > 162/25$) retains 34 wavevectors ($162/25 < d \le 242/25$) and produces Eq. (12).
   - Hilbert–Schmidt variance & orbit average: congruence by $\sqrt{B}$ and adding $I$ produces at least 6 real eigenvalues $\ge 1$, so $\|I + \sqrt{B} M_0 \sqrt{B}\|_{\mathrm{HS}}^2 \ge 6$. Because $(W_v - \bar{v} I)_{g,g} = 0$ and $\|(J_g^* J_h)\|_{\mathrm{HS}}^2 = \tr(P_g P_h) = 1 + (p_g \cdot p_h)^2/(d_g d_h)$, Eq. (13) holds. Averaging over the 48 Cartesian signed permutations $\sigma \in B_3$ (which preserve $\Lambda$ and leave $D_0$ invariant) and applying Parseval $\sum_{q \in \Lambda \setminus \{0\}} |\widehat{w}(q)|^2 = \int_{[0,1]^3} w^2 - f^2 \le f(1 - f)$ yields Eq. (14).
   - Polynomial degrees & certificate: multiplying $A_L, A_U$ by $K - 1$ clears the sole variable denominator; $(K - 1)A_L$ has bidegree $(2, 3)$ and $(K - 1)A_U$ has bidegree $(2, 5)$ in $(f, t)$, so $q_O(f, t)$ is an exact polynomial of degree $\le 6$ in $f$ and $\le 12$ in $t$. Exact rational Bernstein conversion on quarters in $f$ and $[0, 1]$ in $t$ proves $q_O(f, t) \ge 1231754/10^8 > 0$ (lower test, 36 orbits, 13,104 coefficients) and $q_O(f, t) \ge 1055392/10^8 > 0$ (upper test, 20 orbits, 7,280 coefficients).

4. **Section 7 (Exact Empty-Lattice Comparison)**:
   - Nearest-lattice subtraction and $B_3$ symmetry reduce $\mathbb{R}^3$ to the Voronoi wedge $0 \le z_3 \le z_2 \le z_1 \le 1$, $z_1 + z_2 \le 1$ (comparing against $(\pm 2, 0, 0)$ and $(\pm 1, \pm 1, 0)$). Modes outside $[-4, 4]^3$ have $|z + g|^2 \ge 16 > 1809/169 > 242/25$.
   - Local checks on $\|v\|_\infty \le 1/512$ keep all off-shell modes strictly separated and use signed $3 \times 3$ determinant barycentric coordinates to verify that the 4 shell vectors at $k_L$ enclose $\pm e_1, \pm e_2, \pm e_3$ while every 7 of the 9 shell vectors at $k_U$ enclose the origin.
   - Global octree subdivision over 3,863 boxes uses exact endpoint squared-coordinate bounds (valid because $[2(x n + i), 2(x n + i) + 2]$ never contains $0$ in its interior) to certify $\max_k d_{(68)}(k) = 1809/169$ and $\min_k d_{(69)}(k) = 242/25$.

### 2.3 Reproduction of Author Scripts & Independent Adversarial Script

All author scripts were copied to an isolated temporary scratch directory (leaving `./PC1936/` untouched) and executed with assertions enabled:

| Script | Runtime | Observed Output | Status |
|---|---|---|---|
| `python3 -B empty_lattice.py` | `< 1s` | `Exact free edges 1809/169 and 242/25 verified in 3863 boxes` | PASS (exact match) |
| `python3 -B vector_certificate.py` | `~2s` | `Lower 36 orbits, 13104 Bernstein coefficients, minimum rounded down 1231754 / 10^8`<br>`Upper 20 orbits, 7280 Bernstein coefficients, minimum rounded down 1055392 / 10^8` | PASS (exact match) |
| `python3 -B square_certificate.py` | `< 1s` | `Square integral rounded up 20980586 / 10^8`<br>`First shared square gap requires index ratio above 2087/1000` | PASS (exact match) |
| `python3 -B independent.py` (with `SymPy 1.14.0`) | `12s` | `Lower 468 positive Bernstein coefficient polynomials by real-root counting`<br>`Upper 260 positive Bernstein coefficient polynomials by real-root counting` | PASS (exact match) |

We also wrote and executed a standalone, zero-solver-import, pure-Python-stdlib adversarial verification script at `./independent_audit_check.py` (`python3 -B`, 13s runtime):
1. Verified `Challenge.lean` $\Gamma$-point shift $j \mapsto j + 1$ and primitive-cell reduction $k_\sigma \in [-1/2, 1/2]^3 \setminus \{0\}$ across all $48 \times 2$ signed-permutation test momenta.
2. Tested Lemma 1 (both direct and reciprocal forms) numerically via a pure-Python Hermitian Jacobi eigensolver across 20 random nonbinary dielectric profiles ($0$ violations).
3. Evaluated the 2D integral $I$ by 2,000-panel composite Simpson quadrature after analytic inner $y$-integration ($I = 0.2095603623\dots$), cross-checked against 2D torus quadrature across 32 phase shifts $\theta \in [0, 2\pi)$ (confirming $\theta = 0$ is the strict maximizer), proved $I < 0.20976117 < 20981/100000$ via an independent $N = 2500$ rational upper sum, and tested 6 candidate 2D layouts (extremal 3-cosine level set, checkerboard, square rods, square veins, smooth graded cosine, and random measurable layout) at $\rho = 2.087$ via 25-plane-wave TE/TM diagonalization ($0/6$ counterexamples; $\min_{X,Y} \lambda_2^{\mathrm{TM}} < \lambda_1^{\mathrm{TE}}(M)$ in all cases).
4. Expanded all 934 lower-test and 494 upper-test primitive mode-difference polynomials directly in `Challenge.lean` primitive coordinates over all 48 reduced momenta without orbit-size formulas or Bernstein interpolation matrices, verified orbit uniformity across all 36 lower and 20 upper orbits, and certified strict positivity on $[0, 1]^2$ via exact rational Descartes root isolation.
5. Certified $B_0^2 \le (2003/1997)^2 \frac{54/5}{19/2} = \frac{433296972}{378860855} < \frac{23}{20} < \frac{29}{25}$ globally across the Voronoi wedge via an independent 265-simplex longest-edge tetrahedral variance subdivision, plus 1,000 uniform random Brillouin-zone samples in `[-1/2, 1/2]^3` and 1,000 local perturbation tests around $k_L$ and $k_U$.

### 2.4 2020–2026 Prior-Art & Citation Audit

- **Literature novelty check (2020–2026)**: Searches across arXiv and scholarly literature (including forward/related context of Rechtsman & Torquato 2009, Chao et al. 2021/2022 `arXiv:2109.05667`, Maiwald et al. 2022, Itin 2025 `Phys. Rev. B 111, L121404` / `arXiv:2410.17424`, and Itin Dec 2026 `arXiv:2611.32789v2`) found **zero prior publications** establishing either $\rho > 2.087$ for the 2D square first shared TE/TM gap or $\rho > \sqrt{29/25}$ (or any macroscopic bound strictly exceeding $B_0$) for 3D BCC band 136. Itin (`arXiv:2611.32789v2`, Supplement S5 p. 14 and S7 pp. 15–17) explicitly states: *"the only rigorous statement remains the lower bound of S7"* ($c_B = 1.112$ for BCC band 136 at $0.3\%$ gap width).
- **Verification of cited references in `PC1936.tex` & `README.md`**:
  - `[1] A. Itin, Packing the Bragg sphere, arXiv:2611.32789v2, Supplement S7 (2026)`: Verified directly against `itin.pdf` (`arXiv:2611.32789v2 [physics.optics]`, dated Dec 14/15, 2026; author Alexander Itin; full title *Packing the Bragg sphere: complete three-dimensional photonic band gaps at the refractive index of polymers (1.55)*; Supplement S7, Eq. (S6) and Tables S7a/S7b p. 17 give $c_B = 1.112$ for `bcc 136` at $\Delta = 0.3\%$).
  - `[2] D. Titov, A strict contrast improvement for a complete vector Maxwell gap, Physics Commons 398, proof at 7f70a788b03d (2026)`: Verified directly against GitHub Issue `OpenRSI-Foundation/physics-commons#398` and commit `7f70a788b03d058e161dca2f719e0dd737a2a947` (`pc-1936/proof.md`). All attributed formulas ($\sqrt{(B_0^2 - 2^{-180})/(1 - 2^{-180})}$ and $\sqrt{19}/3$) and method descriptions match verbatim.
  - `Challenge.lean` link & hash in `README.md`: Verified directly against cached `physics-commons-tasks` snapshot `dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-001936/tests/verifier/lean/Challenge.lean`; `SHA-256` matches `9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3` byte-for-byte.

### 2.5 PDF & Package Hygiene

- Inspected all 8 pages of `output/pdf/PC1936.pdf` visually and via `pdftotext`:
  - **Zero `??`** or undefined citations/labels.
  - Clean typography, margins, headers/folios (`1 / 8` through `8 / 8`), tables, and display equations; zero overfull/clipped lines.
  - **Zero `__pycache__`** or stray build artifacts inside `./PC1936/`.

---

## 3. remote_build Lean 4.35.0 Verification & Blueprint for `P1-1`

We copied `Challenge.lean` to an isolated temporary directory `./lean_env` on `remote_build`, compiled it under Lean 4.35.0 inside `./lean_env` (`./lean_env env .../lean`), verified clean compilation (`EXIT_CODE=0`, sole warning `declaration uses 'sorry'` at line 80), and immediately deleted `./lean_env`.

**Key Architectural Finding — Why Formalizing `bcc136_sharper_contrast` in Lean 4.35.0 is Highly Tractable**:
The official target theorem in `Challenge.lean` is:
```lean
open PC001936 in
theorem bcc136_sharper_contrast :
    ∃ bound : ℝ, emptyLatticeBound < bound ∧
      ∀ (ε : Coordinates → ℝ) (c : ℝ), PermittivityWithin ε c →
        HasCompleteGap ε → bound ≤ Real.sqrt c
```
Taking `bound = Real.sqrt (29 / 25)` simplifies the formalization dramatically compared to the full continuum Theorem 2:
1. **No PDE or compact-resolvent spectral theory needed**: `Challenge.lean` defines `FourierField := Mode →₀ Amplitude` (finitely supported sums) and `minMax` directly as `sInf` over $j$-dimensional subspaces `S : Submodule ℂ FourierField` with `S ≤ transverse k`. For the lower test, `minMax ε k 136 ≤ z` implies that for small $\eta > 0$ (e.g. $\eta = 10^{-5}$, absorbed by the $> 10^{-2}$ polynomial margin) there exists an actual 136-dimensional subspace $S \le \text{transverse } k$ on which `rayleigh ε k h ≤ z + η`. For the upper test, restricting `rayleigh` to the finite 142-dimensional trial subspace `V₁₄₂ ≤ transverse k` requires only finite-dimensional Hermitian Rayleigh–Ritz / Courant–Fischer in Mathlib.
2. **No infinite Fourier completeness needed**: Eq. (14) needs only **finite Bessel's inequality** $\sum_{q \in F \setminus \{0\}} |\widehat{w}(q)|^2 \le \int_{[0,1]^3} w(x)^2\,dx - \left(\int_{[0,1]^3} w(x)\,dx\right)^2 \le f(1 - f)$ over the finite set $F \subset \mathbb{Z}^3 \setminus \{0\}$ of retained mode differences, proved directly by expanding $\int_{[0,1]^3} \big|w(x) - f - \sum_{q \in F \setminus \{0\}} \widehat{w}(q) e^{2\pi i q \cdot x}\big|^2 dx \ge 0$ using pairwise orthogonality of `planeWave` on `[0, 1]^3`!
3. **Univariate degree-6 polynomials at $t = 1$ only**: Fixing $t = 1$ ($K = 29/25, R_* = 2003/1997$) eliminates the degree-12 variable $t$ completely, leaving only 36 + 20 = 56 univariate degree-6 polynomials in $f \in [0, 1]$ (certified positive by 4-quarter degree-6 Bernstein expansion via `norm_num`).
4. **265-simplex `emptyLatticeBound` upper bound**: To prove `emptyLatticeBound < Real.sqrt (29 / 25)`, one does not need the exact extremum $B_0$ in Lean; proving `sSup (bandFrequency 1 136 '' reciprocalCell) ≤ Real.sqrt (54 / 5)` and `sInf (bandFrequency 1 137 '' reciprocalCell) ≥ Real.sqrt (19 / 2)` via the 265-tetrahedron covering suffices since $(2003/1997)\sqrt{(54/5)/(19/2)} < \sqrt{29/25}$.

---

## 4. Explicit `P1` Action Items Required for `APPROVED`

| ID | Category | Exact Fix Required |
|---|---|---|
| **`P1-1`** | Official Lean 4.35.0 Formalization | Formalize `bcc136_sharper_contrast` (`bound = Real.sqrt (29 / 25)`) against exact `Challenge.lean` on `remote_build` with Lean 4.35.0, verify `leanchecker` and `#print axioms bcc136_sharper_contrast` $\subseteq$ `{propext, Classical.choice, Quot.sound}` with zero `sorry`, and include `Solution.lean` in the package. |
| **`P1-2`** | Verification Archive Packaging | Add a unified `check.py` runner, capture golden output in `checks.txt`, document optional `sympy==1.14.0` in `requirements.txt` (keeping primary certificates pure Python stdlib), generate `SHA256SUMS`, and pack a clean `PC1936-verification.zip` archive (zero `__pycache__`). |
| **`P1-3`** | Bibliography & Exposition Tightening | In `PC1936.tex`: (1) cite the official posing review Chao et al. (`Nat. Rev. Phys. 4, 543–559 (2022), arXiv:2109.05667`) and Rechtsman & Torquato (`Phys. Rev. B 80, 155126 (2009)`), and give Itin's full title in `[1]`; (2) state the general point-group / band-$j$ orbit-averaged bound at the end of Section 5 as an explicit numbered Proposition/Theorem; (3) add one sentence on p. 1 noting applicability to unnormalized $1 \le \varepsilon \le c$ (`PermittivityWithin ε c`), and one parenthetical on p. 7 line 272 clarifying that coordinate absolute-value multiplicities $n_i$ include $0$ with multiplicity $3 - m$. |

---

## 5. Verification Accounting (Checked vs. Skipped vs. Unverified)

- **Checked**:
  - Verbatim `problem.json` scope, `settled`/`still_open` boundaries, `physics-commons#398` history and proof (`7f70a788b03d`), and official `Challenge.lean` (`SHA-256` verified, compiled on `remote_build` under Lean 4.35.0).
  - Every lemma, operator inequality, domain/core step, coordinate map, phase maximization, truncation scaling, polynomial degree, Bernstein certificate, and Voronoi-wedge subdivision in `PC1936.tex`.
  - Execution of all four author scripts (`empty_lattice.py`, `vector_certificate.py`, `square_certificate.py`, `independent.py`) plus our standalone stdlib script `independent_audit_check.py`.
  - Citation metadata and exact locators in Itin (`arXiv:2611.32789v2`, Supplement S7) and Titov (`#398`), 2020–2026 prior-art search, and visual/`pdftotext` inspection of `output/pdf/PC1936.pdf`.
- **Skipped**:
  - Unpacking `<PC_ID>-verification.zip` and running `shasum -a 256 -c SHA256SUMS` / `check.py` against `checks.txt`, because no `.zip` archive, `SHA256SUMS`, `check.py`, or `checks.txt` exists yet in `./PC1936/` (logged as `P1-2`).
- **Remains Unverified in Lean 4**:
  - Machine-checked Lean 4.35.0 proof of `PC001936.bcc136_sharper_contrast`, as no `.lean` solution file is currently provided in `./PC1936/` (logged as `P1-1`).


---

## 6. Round-2 Final Re-Audit (`PC1936-verification.zip`)

- **Re-Audit Date**: 2026-12-23
- **Frozen Archive**: `./output/PC1936-verification.zip`
- **Archive `SHA-256`**: `9ad976d7a282bb999a8fbe4229978c71ea350694fe93c51f69ad6c0610ea030f`
- **Package Directory**: `./output/PC1936/` (verified byte-for-byte identical to the unpacked archive via `diff -r`)
- **Updated Defect Counts**: **`P0 = 0`**, **`P1 = 0`**
- **Unambiguous Final Verdict**: **`APPROVED`**

### 6.1 Archive Integrity, Deterministic Script Reproduction, and 3-Pass LaTeX Rebuild

We unpacked `PC1936-verification.zip` (`686,762` uncompressed bytes across 14 files in `PC1936/`, zero `__pycache__`, zero `.DS_Store`, zero stray files) into an isolated `/tmp/audit_pc1936_r2_9917` workspace and executed all deterministic checks:

1. **Checksums (`shasum -a 256 -c SHA256SUMS`)**: Passed `13/13` tracked files (`OK`), including:
   - `Challenge.lean`: `9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3` (`3,434` bytes, exact match with official `physics-commons-tasks` snapshot)
   - `Solution.lean`: `d6c3f84fd42654896dc80366a46f020068c0194b5baaa1f96b99d56d039ac128` (`347,142` bytes, `6,486` lines)
   - `PC1936.tex`: `bb9f0bccda2ba229a48fff4a72a6b95c3ee1c1780be21f3bbc80b559e25920e9` (`29,363` bytes, `406` lines)
   - `PC1936.pdf`: `7dc6607e8f0737bdc40a37fec72c860fe6d61e14226ec2901a052d276195bbb6` (`285,084` bytes, `10` pages)
   - `check.py`: `f8c4a943b2fb618a4d95765a256f4bb618edd94aadad1b41e79480cf1d2be97a` (`3,031` bytes)
   - `checks.txt`: `698be60c76940a9553d5deb6206a0b50315a37f8c95cb791ac27a7d39ca46933` (`741` bytes)
2. **Primary Verification Runner**:
   - `/usr/bin/python3 -B -W error check.py | diff -u checks.txt -`: **0 differences** (exact byte-for-byte match).
   - `python3 -B -W error check.py | diff -u checks.txt -`: **0 differences** (exact byte-for-byte match).
   - Optional secondary cross-check `python3 -B independent.py` (`SymPy 1.14.0`): **passed** (`468` lower + `260` upper positive Bernstein coefficient polynomials parsed directly from the updated 10-page `PC1936.tex`).
3. **3-Pass `pdflatex` Rebuild & Visual Inspection**:
   - Recompiled `PC1936.tex` across 3 passes of `pdflatex -interaction=nonstopmode -halt-on-error` in an isolated build subdirectory.
   - Inspected `PC1936.log` and all 10 rendered PDF pages (`1 / 10` through `10 / 10`): **zero LaTeX/font/hyperref warnings, zero overfull or underfull `\hbox`/`\vbox` boxes, zero `??` unresolved references**, clean layout and pagination, and **100% identical text** (`diff -u` on `pdftotext` outputs empty) to the archived `PC1936.pdf`.

### 6.2 Official Physics Commons Lean 4.35.0 Verifier Replay on `remote_build`

We inspected the official Physics Commons V1 Lean verifier (`tests/verifier/check.py` in `physics-commons-tasks`) and replayed every check stage against `Challenge.lean` and `Solution.lean` inside an isolated temporary directory `./lean_env` on `remote_build` using Lean 4.35.0 (`./lean_env`):

1. **Official Verifier Pre-Screen & Source Audit**:
   - File size `347,142` bytes is well below the `2,000,000`-byte cap.
   - Scanned comment-stripped code against all official `FORBIDDEN` patterns (`debug.skipKernelTC`, `Lean.Elab.Command` / `elab_rules` / `macro_rules` / `@[command_elab]`, `import Challenge`, `@[implemented_by]` / `@[extern]`) plus `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `ofReduceBool`, `trustCompiler`, and custom `notation`/`syntax`/`macro`/`elab`: **0 matches across all categories**.
   - Verified lines `1..77` of `Solution.lean` (`import Mathlib` through `end PC001936`) match `Challenge.lean` lines `1..77` byte-for-byte, `namespace PC001936` is never reopened to shadow any declaration, and `open PC001936 in theorem bcc136_sharper_contrast` is declared in the root namespace matching `Challenge.lean` lines `79..83` verbatim.
2. **Standalone Compilation from Scratch (`lean`)**:
   - Executed `lake env lean -R $RDIR -o $RDIR/Solution.olean $RDIR/Solution.lean` inside `lean_env`: **`SOLUTION_COMPILE_EXIT=0`** (`171s`), zero errors, zero warnings.
3. **Independent Signature, Definition & Axiom Audit (`AuditCheck.lean`)**:
   - Compiled an independent check file importing `Solution`, verifying definitional equality (`rfl`) of `PC001936.unitCell`, `PC001936.reciprocalCell`, `PC001936.wavevector`, `PC001936.bandFrequency`, and `PC001936.emptyLatticeBound`, binding `bcc136_sharper_contrast` to its full expanded target type, and running `#print axioms bcc136_sharper_contrast`:
     ```text
     'bcc136_sharper_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
     AUDITCHECK_EXIT=0
     ```
     Zero `sorryAx`, zero `Lean.ofReduceBool`, zero user axioms.
4. **Standalone Kernel Replay (`leanchecker`)**:
   - Executed `leanchecker --verbose Solution`: **`replaying Solution`**, **`LEANCHECKER_EXIT=0`** (`194s`).
5. **Official Physics Commons Judge (`lake comparator`)**:
   - Executed `lake comparator --config=comparator_all.json` with the exact official Physics Commons configuration `{"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["bcc136_sharper_contrast"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`:
     - Built and exported `Challenge` and `Solution` via `leanexport`, compared elaborated types and every referenced definition recursively, checked permitted axioms, and replayed the exported proof through Lean's default kernel:
       ```text
       Running Lean default kernel on solution
       Lean default kernel accepts the solution
       Your solution is okay!
       LAKE_COMPARATOR_EXIT=0 SECONDS=676
       ```
6. **Cleanup**: Both `./lean_env` on `remote_build` and `/tmp/audit_pc1936_r2_9917` locally were removed immediately and verified absent.


| Round-1 Item | Status | Verification Evidence |
|---|---|---|
| **`P1-1`** (Lean 4.35.0 formalization of `bcc136_sharper_contrast`) | **RESOLVED** | 6,486-line `Solution.lean` proves `bcc136_sharper_contrast` with `bound = Real.sqrt (29 / 25)` and passes `lean`, `AuditCheck.lean`, `leanchecker --verbose`, and official `lake comparator` (`Your solution is okay!`). |
| **`P1-2`** (Frozen verification archive & runner) | **RESOLVED** | `PC1936-verification.zip` includes pure-stdlib `check.py`, golden `checks.txt`, `SHA256SUMS`, `requirements.txt` (`sympy==1.14.0` documented as optional), and `lean_check.log`; `shasum -a 256 -c SHA256SUMS` and `check.py | diff -u checks.txt -` pass 100%. |
| **`P1-3`** (Bibliography, Proposition 1, Section 8, and clarifications) | **RESOLVED** | Verified `[1]` Itin full title, `[3]` Chao et al. (`Nat. Rev. Phys. 4, 543–559 (2022), arXiv:2109.05667`), `[4]` Rechtsman & Torquato (`Phys. Rev. B 80, 155126 (2009)`), mathematically exact numbered **Proposition 1** (pp. 6–7), accurate **Section 8** matching `Solution.lean` tokens (`upperTree`, `lowerTree`, `219/20`, `19/2`, quadratic orbit envelopes, `ModeSpace`), unnormalized $1 \le \varepsilon \le c$ remark (p. 1), and zero-coordinate multiplicity $3 - m$ remark (p. 8). |


### 6.4 Final Verification Summary

- **Final Counts**: **`P0 = 0`**, **`P1 = 0`**
- **Final Verdict**: **`APPROVED`**