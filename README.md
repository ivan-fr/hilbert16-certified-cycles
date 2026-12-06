# Explicit Finite-Amplitude Certified Limit Cycles for Hilbert's 16th and Smale's 13th Problems

[![CI](https://github.com/ivan-fr/hilbert16-certified-cycles/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/hilbert16-certified-cycles/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

This repository provides **9 explicit, exact-rational planar polynomial vector fields** exhibiting **71 rigorously certified, hyperbolic, minimal-period, pairwise disjoint finite-amplitude limit cycles** across four classical families of Hilbert's 16th Problem and Smale's 13th Problem, together with:

1. A **pure-kernel Lean 4.36.0 formalization** (`lean/Hilbert16/`, 27 audited theorems, zero `sorry`/`admit`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) proving:
   - the **Two-Focus Planar Cubic Kukles Algebraic Obstruction Theorem** (no non-center simultaneous weak focus of order $\ge 2$ exists; every real solution of $L_0 = L_1 = L_2 = 0$ at both foci lies either on the time-reversible branch with $\mu(x) = e^{-2 a_3 x - a_6 x^2}$ or on the Darboux two-center branch with exact rational quadratic inverse integrating factor $M(x,y) = y^2 + (1-a^2)b_2(x-a)y - (1-a^2)(x-a)^2$);
   - exact non-Hamiltonian reversible integrating factors and first integrals $H(x,y) = G(x) - \frac{y}{\alpha} - \frac{1}{\alpha^2}\log(1-\alpha y)$ plus normal-form degree equivalence for generalized Lienard systems;
   - exact $C_4$-anti-invariance and vanishing first-order Melnikov integral ($M_1 \equiv 0$) for pure second-order Melnikov cubic perturbations;
   - the general-dimension Krawczyk-Banach existence, uniqueness, and Jacobian nonsingularity theorem; and
   - exact polynomial degrees and equilibrium classifications of our concrete rational witnesses.
2. A **standalone, read-only pure-Python `mpmath.iv` verifier** (`verifier/verify_hilbert16.py` + `verifier/witnesses.json` + `verifier/SHA256SUMS`, stdlib + `mpmath` only) that independently certifies all **71/71 limit cycles** using 36-digit (~119-bit) outward-rounded Taylor-jet + Lohner QR integration, sparse multi-shooting Krawczyk-Banach contraction, rigorous Liouville Floquet multiplier enclosures, minimal-period transversality, and pairwise tube-box disjointness.
3. The full **LaTeX manuscript and compiled PDF** (`paper/hilbert16_certified_cycles.tex`, `paper/hilbert16_certified_cycles.pdf`).

---

## Summary of Certified Exact-Rational Systems (9 Systems, 71 Limit Cycles)

All limit cycles below are explicit **finite-amplitude** ($O(1)$) hyperbolic periodic orbits of concrete exact-rational polynomial vector fields (rather than asymptotic $\varepsilon \to 0$ existence statements).

> **Notation for Generalized Lienard Systems:** We report **both** standard conventions in the literature:
> - `H(m, n)` with $m = \deg F$ and $n = \deg g$ for $\dot{x} = y - F(x),\; \dot{y} = -g(x)$ (equivalently $\dot{x} = y,\; \dot{y} = -g(x) - f(x)y$ with $f = F'$), and
> - `(deg f, deg g) = (m - 1, n)`.

| System ID | Family | Exact Degrees | Certified Cycles | Stability / Annulus Distribution | Max Krawczyk `q` (`mpmath.iv`) | Max Box Radius `r` (`mpmath.iv`) |
|---|---|---|---:|---|---:|---:|
| `kukles_cubic_7` | Canonical Planar Cubic Kukles | $\deg Q = 3$ | **7 / 7** | Strictly alt. `U-S-U-S-U-S-U` around unique eq. `(0, 0)` | `4.76e-02` | `1.69e-14` |
| `lienard_deg6_4` | Classical Lienard (Smale 13th) | $\deg F = 6$ (`L(6)`) | **4 / 4** | Strictly alt. `S-U-S-U` around unique eq. `(0, 0)` | `3.40e-05` | `1.22e-14` |
| `lienard_deg7_5` | Classical Lienard (Smale 13th) | $\deg F = 7$ (`L(7)`) | **5 / 5** | Strictly alt. `S-U-S-U-S` around unique eq. `(0, 0)` | `9.05e-04` | `1.30e-14` |
| `gen_lienard_h7_5` | Generalized Lienard | `H(7, 5)` / `deg(f,g)=(6,5)` | **9 / 9** | `L=2, C=2, R=1, MidCR=2, O=2` (all 5 annuli) | `2.51e-02` | `3.18e-13` |
| `gen_lienard_h7_3` | Generalized Lienard | `H(7, 3)` / `deg(f,g)=(6,3)` | **8 / 8** | `L=3, R=3, O=2` | `4.20e-05` | `1.58e-14` |
| `gen_lienard_h6_3` | Generalized Lienard | `H(6, 3)` / `deg(f,g)=(5,3)` | **6 / 6** | `L=3, R=2, O=1` | `3.16e-05` | `2.03e-14` |
| `cubic_h3_type1_11` | Planar Cubic `H(3)` (Type-1) | $\deg(P, Q) = (3, 3)$ | **11 / 11** | Classic 5-center `[2,2,2,2,1,1,0,1]` (9 terms total) | `2.25e-04` | `3.89e-14` |
| `cubic_h3_type2_11` | Planar Cubic `H(3)` (Type-2) | $\deg(P, Q) = (3, 3)$ | **11 / 11** | Asymmetric 20-param `[1,2,2,1,2,2,0,1]` (doubled eyes) | `9.72e-04` | `1.92e-13` |
| `cubic_h3_m2_c4_10` | Planar Cubic `H(3)` (Pure $M_2$) | $\deg(P, Q) = (3, 3)$ | **10 / 10** | $C_4$-anti-invariant $M_1 \equiv 0$, `|rho - 1| >= 4.47e-10` | `8.77e-02` | `1.27e-13` |
| **TOTAL** | **4 Classical Families** | — | **71 / 71** | **All hyperbolic, minimal-period, pairwise disjoint** | `< 0.088` | `< 3.2e-13` |

### Scope & Verification Boundaries

We explicitly separate the two layers of verification:
- **Lean 4.36.0 (`lean/Hilbert16/`)** certifies the **symbolic algebraic and analytical theorems**: the two-focus planar cubic Kukles obstruction and its reversible & Darboux integrating factors, the non-Hamiltonian reversible Lienard first integral and normal-form degree equivalence, $C_4$-anti-invariance ($M_1 \equiv 0$), the general-dimension Krawczyk-Banach uniqueness theorem, and the exact polynomial degrees and equilibrium sets of our concrete witnesses.
- **Standalone Python `mpmath.iv` (`verifier/verify_hilbert16.py`)** independently certifies the **71 concrete limit cycles** (existence, local uniqueness, strict hyperbolicity $\rho \neq 1$, minimal period, and pairwise disjointness) directly from the exact rational polynomials in `verifier/witnesses.json` using outward-rounded 36-digit interval arithmetic.

---

## Reproducing All Verification Checks

### 1. Verify Checksums & Run the Standalone `mpmath.iv` Verifier

```bash
cd verifier
sha256sum -c SHA256SUMS
pip install mpmath
# Verify a single system (e.g., H(7,5) with 9 cycles, ~65s on 8 cores):
python3 verify_hilbert16.py --system gen_lienard_h7_5 --workers 8
# Or verify all 9 systems (71 limit cycles):
python3 verify_hilbert16.py --workers 8
```

### 2. Build & Audit the Pure-Kernel Lean 4.36.0 Formalization

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

All 27 theorems in `CheckAxioms.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `partial`.

### 3. Build the LaTeX Manuscript

```bash
tectonic -X compile paper/hilbert16_certified_cycles.tex
```

---

## Citation

If you use these certified vector fields, the standalone verifier, or the Lean 4 formalization, please cite `CITATION.cff` or the paper `paper/hilbert16_certified_cycles.pdf`.
