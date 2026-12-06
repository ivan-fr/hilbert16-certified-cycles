# Explicit Finite-Amplitude Certified Limit Cycles for Hilbert's 16th and Smale's 13th Problems (v2.1)

[![CI](https://github.com/ivan-fr/hilbert16-certified-cycles/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/hilbert16-certified-cycles/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

This repository provides **12 explicit, exact-rational planar polynomial vector fields** exhibiting **109 rigorously certified, hyperbolic, minimal-period, strictly pairwise disjoint finite-amplitude limit cycles** across four classical families of Hilbert's 16th Problem and Smale's 13th Problem — including a **new lower bound at `deg(f, g) = (10, 3)`** and **explicit finite-amplitude realizations** of the standing cubic-restoring ($\deg g = 3$) generalized Lienard bounds:

- **`deg(f, g) = (10, 3)` / `H(11, 3) >= 13`** (`13/13`, `L=5, R=5, O=3`): **new lower bound (+1)** improving upon Xiong (2024, *JDE* 380: $n + \lfloor n/4\rfloor = 12$) and Wei-Zhang-Zhang (2021, *JDE* 300: `12`), and +3 over Han-Yang-Li (2023, *JDE* 347: `10`) and Yang-Han-Romanovski (2010: `10`).
- **`deg(f, g) = (8, 3)` / `H(9, 3) >= 10`** (`10/10`, `L=4, R=4, O=2`): explicit finite-amplitude realization matching Xiong (2024: `10`) and improving upon Wei-Zhang-Zhang (2021: `9`), Han-Yang-Li (2023: `9`), and Yang-Han-Romanovski (2010: `9`) by `+1`.
- **`deg(f, g) = (12, 3)` / `H(13, 3) >= 15`** (`15/15`, `L=6, R=6, O=3`): explicit finite-amplitude realization matching Xiong (2024: `15`) and improving upon Wei-Zhang-Zhang (2021: `14`) and Han-Yang-Li (2023: `14`) by `+1`.

All results are backed by two independent, continuously integrated verification tracks:

1. A **pure-kernel Lean 4.36.0 formalization** (`lean/Hilbert16/`, **35 audited theorems**, zero `sorry`/`admit`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) proving:
   - the **Two-Focus Planar Cubic Kukles Algebraic Obstruction Theorem** (every real solution of $L_0 = L_1 = L_2 = 0$ at both foci lies either on the time-reversible branch with $\mu(x) = e^{-2 a_3 x - a_6 x^2}$ or on the Darboux two-center branch with exact rational quadratic inverse integrating factor $M(x,y) = y^2 + (1-a^2)b_2(x-a)y - (1-a^2)(x-a)^2$);
   - exact non-Hamiltonian Darboux-reversible integrating factors, first integrals $H(x,y) = G(x) - \frac{y}{\alpha} - \frac{1}{\alpha^2}\log(1-\alpha y)$, exact invariant line $y = 1/\alpha$, odd-$g$ time-reversibility, and normal-form degree equivalence for generalized Lienard systems;
   - exact $C_4$-anti-invariance and vanishing first-order Melnikov integral ($M_1 \equiv 0$) for pure second-order Melnikov cubic perturbations;
   - the general-dimension Krawczyk-Banach existence, uniqueness, and Jacobian nonsingularity theorem; and
   - exact polynomial degrees and equilibrium classifications of all concrete rational witnesses.
2. A **standalone, read-only pure-Python `mpmath.iv` verifier** (`verifier/verify_hilbert16.py` + `verifier/witnesses.json` + `verifier/SHA256SUMS`, stdlib + `mpmath` only) that independently certifies all **109/109 limit cycles** using outward-rounded arbitrary-precision (`36` to `48` decimal digits / `~119` to `~159` bits) Taylor-jet + Lohner QR integration, sparse multi-shooting Krawczyk-Banach contraction, rigorous Liouville Floquet multiplier enclosures, minimal-period transversality, and pairwise tube-box disjointness.
3. The full **LaTeX manuscript and compiled PDF** (`paper/hilbert16_certified_cycles.tex`, `paper/hilbert16_certified_cycles.pdf`).

---

## Summary of Certified Exact-Rational Systems (12 Systems, 109 Limit Cycles)

> **Notation for Generalized Lienard Systems:** We report **both** standard conventions in the literature:
> - `H(m, n)` with $m = \deg F$ and $n = \deg g$ for $\dot{x} = y - F(x),\; \dot{y} = -g(x)$ (equivalently $\dot{x} = y,\; \dot{y} = -g(x) - f(x)y$ with $f = F'$), and
> - `(deg f, deg g) = (m - 1, n)`.

| System ID | Family | Exact Degrees | Certified Cycles | Stability / Annulus Distribution | Max Krawczyk `q` (`mpmath.iv`) | Max Box Radius `r` (`mpmath.iv`) |
|---|---|---|---:|---|---:|---:|
| **`gen_lienard_wr_10_3`** | **Gen. Lienard (NEW BOUND)** | `deg(f,g)=(10,3)` / `H(11,3)` | **13 / 13** | `L=5, R=5, O=3` (`+1` over Xiong 2024 & WZZ 2021) | `1.04e-02` | `4.05e-14` |
| `gen_lienard_wr_8_3` | Gen. Lienard (Explicit) | `deg(f,g)=(8,3)` / `H(9,3)` | **10 / 10** | `L=4, R=4, O=2` (ties Xiong 2024; `+1` over WZZ/HYL) | `2.73e-03` | `1.22e-13` |
| `gen_lienard_wr_12_3` | Gen. Lienard (Explicit) | `deg(f,g)=(12,3)` / `H(13,3)` | **15 / 15** | `L=6, R=6, O=3` (ties Xiong 2024; `+1` over WZZ/HYL) | `7.33e-01` | `8.57e-14` |
| `kukles_cubic_7` | Canonical Planar Cubic Kukles | $\deg Q = 3$ | **7 / 7** | Strictly alt. `U-S-U-S-U-S-U` around unique eq. `(0, 0)` | `4.76e-02` | `1.69e-14` |
| `lienard_deg6_4` | Classical Lienard (Smale 13th) | $\deg F = 6$ (`L(6)`) | **4 / 4** | Strictly alt. `S-U-S-U` around unique eq. `(0, 0)` | `3.40e-05` | `1.22e-14` |
| `lienard_deg7_5` | Classical Lienard (Smale 13th) | $\deg F = 7$ (`L(7)`) | **5 / 5** | Strictly alt. `S-U-S-U-S` around unique eq. `(0, 0)` | `9.05e-04` | `1.30e-14` |
| `gen_lienard_h7_5` | Generalized Lienard | `deg(f,g)=(6,5)` / `H(7,5)` | **9 / 9** | `L=2, C=2, R=1, MidCR=2, O=2` (all 5 annuli) | `2.51e-02` | `3.18e-13` |
| `gen_lienard_h7_3` | Generalized Lienard | `deg(f,g)=(6,3)` / `H(7,3)` | **8 / 8** | `L=3, R=3, O=2` (ties YHR 2010 explicitly) | `4.20e-05` | `1.58e-14` |
| `gen_lienard_h6_3` | Generalized Lienard | `deg(f,g)=(5,3)` / `H(6,3)` | **6 / 6** | `L=3, R=2, O=1` (`+1` over HDM 2014) | `3.16e-05` | `2.03e-14` |
| `cubic_h3_type1_11` | Planar Cubic `H(3)` (Type-1) | $\deg(P, Q) = (3, 3)$ | **11 / 11** | Classic 5-center `[2,2,2,2,1,1,0,1]` (9 terms total) | `2.25e-04` | `3.89e-14` |
| `cubic_h3_type2_11` | Planar Cubic `H(3)` (Type-2) | $\deg(P, Q) = (3, 3)$ | **11 / 11** | Asymmetric 20-param `[1,2,2,1,2,2,0,1]` (doubled eyes) | `9.72e-04` | `1.92e-13` |
| `cubic_h3_m2_c4_10` | Planar Cubic `H(3)` (Pure $M_2$) | $\deg(P, Q) = (3, 3)$ | **10 / 10** | $C_4$-anti-invariant $M_1 \equiv 0$, `|rho - 1| >= 4.47e-10` | `8.77e-02` | `1.27e-13` |
| **TOTAL** | **4 Classical Families** | — | **109 / 109** | **All hyperbolic, minimal-period, pairwise disjoint** | `< 0.74` | `< 3.2e-13` |

### Scope & Verification Boundaries

- **Lean 4.36.0 (`lean/Hilbert16/`)** certifies all **35 symbolic algebraic and analytical theorems**: the two-focus planar cubic Kukles obstruction and its reversible & Darboux integrating factors, the non-Hamiltonian Darboux-reversible Lienard first integral, invariant line $y = 1/\alpha$, odd-$g$ time-reversibility, and normal-form degree equivalence, $C_4$-anti-invariance ($M_1 \equiv 0$), the general-dimension Krawczyk-Banach uniqueness theorem, and the exact polynomial degrees and equilibrium sets of our concrete witnesses.
- **Standalone Python `mpmath.iv` (`verifier/verify_hilbert16.py`)** independently certifies all **109/109 concrete limit cycles** (existence, local uniqueness, strict hyperbolicity $\rho \neq 1$, minimal period, and pairwise disjointness) directly from the exact rational polynomials in `verifier/witnesses.json` using outward-rounded interval arithmetic (`36` to `48` decimal digits).

---

## Reproducing All Verification Checks

### 1. Verify Checksums & Run the Standalone `mpmath.iv` Verifier

```bash
cd verifier
sha256sum -c SHA256SUMS
pip install mpmath
# Verify one of the new world records (e.g., deg(f,g)=(12,3) with 15 cycles, ~145s on 8 cores):
python3 verify_hilbert16.py --system gen_lienard_wr_12_3 --workers 8
# Or verify all 12 systems (109 limit cycles):
python3 verify_hilbert16.py --workers 8
```

### 2. Build & Audit the Pure-Kernel Lean 4.36.0 Formalization

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

All 35 theorems in `CheckAxioms.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `partial`.

### 3. Build the LaTeX Manuscript

```bash
tectonic -X compile paper/hilbert16_certified_cycles.tex
```
