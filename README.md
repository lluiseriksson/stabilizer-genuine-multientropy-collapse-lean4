# Stabilizer Genuine Multi-Entropy Collapse (Lean 4 + Zero-Float Verification)

Companion formalization and exact verification repository for:

> **Characteristic Phase Diagram of Stabilizer Genuine Multi-Entropy Collapse: Universal Coxeter Factorization, Semisimple Maschke Collapse, and Minimal Six-Qubit Modular Refutation**
> Lluis Eriksson (December 2026)

## Overview

This repository provides three independent automated verification layers accompanying the manuscript (`paper/main.tex`):

1. **Exact Rational Verifier (`scripts/verify_zero_float.py`)**
   - Uses exact integers and `fractions.Fraction` exclusively (passing a syntactic self-AST audit `AST=(0, 0, 0, 0, 0)` with zero float literals, zero `float`/`complex` calls, zero floating-point library imports, and zero source-level `/` operators).
   - Verifies Coxeter factorization at $n=2$ (including $q=4, n=2$ non-CSS $\mathbb{Z}_4$ phase cancellation), semisimple commutator ranks over $\mathbb{F}_4$/$\mathbb{F}_5$, the exact modular defect of $\lvert\Psi_4\rangle$ ($n \le 6$), all $13$ mergers of $\lvert\Psi_4\rangle$ plus $72+42$ three-party core-leaf merger configurations ($n \le 5, p \le 7$), exhaustive verification over all $1{,}024$ labeled five-qubit graph states ($34$ isomorphism classes, with Gauss sign $+1$ certified across all $34 \times 51 = 1{,}734$ merged partitions) plus all $51$ partitions of $P_6$, all $202$ partitions of $\lvert\Phi_6\rangle^{(2)}$ at $(2,6,4)$ + full 10-term $\Delta_{\mathrm{Gauss}}^{(6,4)}$, same-prime integer dual vectors at $(3,4,3)$, $(2,5,4)$, $(2,6,4)$, and $(3,6,3)$, plus $20$ deterministic brute-force Arf cross-checks (`dim <= 8`, nonzero linear terms, all signs `{-1, 0, +1}`).
   - Generates `certs/zero_float_certificate.json`.

2. **Adversarial Numerical and Direct Tensor-Contraction Suite (`tests/test_adversarial.py`)**
   - $15$ parametrized `pytest` test cases (across $8$ test functions) verifying direct Hilbert-space statevector replica contractions (without $\mathbb{F}_p$ rank shortcuts) to $< 10^{-12}$, including $8$-copy $q=4, n=2$ contractions on non-CSS $K_4$ and $C_4$, local-Clifford invariance, direct bosonic Gaussian verification of the corrected Eq. (37) coefficients, and randomized stress tests.

3. **Companion Pure-`Init` Lean 4.36.0 Library (`lean/StabilizerGM/`)**
   - $47$ public lemmas across $4$ modules (`Basic.lean`, `CoxeterAndSemisimple.lean`, `ModularDefect.lean`, `SixQubitRefutation.lean`), built with `lake build --wfail`.
   - $100\%$ audited in `lean/AuditAxioms.lean` (`certs/lean_axioms_audit.txt`) with dependencies strictly confined to core Lean axioms (`propext`, `Quot.sound`), zero `sorry`, zero `Classical.choice`, and zero `native_decide`.
   - Scope note: machine-checks the discrete algebraic, combinatorial, and finite-arithmetic primitives (`GF4` axioms, `[A, D]` skew/zero-diagonal identities, constructive finite pigeonhole, mod-4 parity identities, polynomial dimension-counting identities, $\mathbb{Z}_3^2$/$\mathbb{Z}_4^2$ witness verification of $\mathcal{D}x_3^{(0)} \in W \setminus W_{\mathrm{indep}}$, and rational affine-impossibility deductions from hard-coded integer entropy matrices certified by Python at $(2,5,4)$, $(3,4,3)$, and $(2,6,4)$); the analytic proofs of Theorems 1-4 and Lemmas 1-3 are presented in `paper/main.tex`.

## Reproducing All Verification Layers

```bash
# Layer 1: Zero-float, zero-division exact verification
python3 -O -W error scripts/verify_zero_float.py

# Layer 2: Adversarial numerical and direct Hilbert-space tensor tests
pytest -q -W error tests/test_adversarial.py

# Layer 3: Pure-Init Lean 4.36.0 build + 100% axiom audit
cd lean
lake build --wfail
lake env lean AuditAxioms.lean > ../certs/lean_axioms_audit.txt
! grep -E "sorryAx|Classical\.choice|ofReduceBool|trustCompiler" ../certs/lean_axioms_audit.txt
```

## License

MIT License (see `LICENSE`).
