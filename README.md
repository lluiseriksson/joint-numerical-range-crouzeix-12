# Spectral Constants, Harmonic Dichotomies, and Obstructions for Polynomials on the Joint Numerical Range

Author: Lluis Eriksson

Companion verification repository for the resolution of AIM Crouzeix Workshop Problem 12.1 (2017) across real harmonic polynomials, Clifford-Weyl symmetrized polynomials, the full space of noncommutative quadratics, and three or more Hermitian matrices.

## Main Results

1. **Harmonic Crouzeix Dichotomy (Theorem 1.1):**
   - For all $n \ge 1$ and $W(A) \subseteq \overline{\mathbb{D}}$, $\|\operatorname{Re} q(A)\| \le 3 \sup_{\overline{\mathbb{D}}} |\operatorname{Re} q|$; on $J_2 = \bigl(\begin{smallmatrix}0&2\\0&0\end{smallmatrix}\bigr)$, the exact sharp constant is $\frac{1}{3} + \frac{2\sqrt{3}}{\pi} \approx 1.4359911242$.
   - Across all $A \in M_2(\mathbb{C})$ and all real harmonic polynomials, the exact sharp constant is $1 + \frac{\pi}{2} \approx 2.5707963268$.
   - Across all dimensions $n = 2m$, no finite uniform constant exists: a Daleckii-Krein thin-strip perturbation yields $\frac{2}{\pi}(H_{m-1} - 1 + \frac{1}{m}) = \Omega(\log n)$ blow-up, strictly exceeding $1 + \frac{\pi}{2}$ by $n = 176$ ($> 2.5848$) and $3$ by $n = 342$ ($> 3.0059$).
2. **Clifford-Weyl Pochhammer Blow-Up (Theorem 1.2):**
   - Standard ordering on $(\sigma_1, \sigma_2)$ gives exponential blow-up $4^k$ and $2^k$ already at $n = 2$.
   - Complete Weyl symmetrization of $(x_1^2 + \dots + x_d^2)^k$ on $d$ anticommuting Hermitian involutions equals the exact Pochhammer ratio $\frac{(d/2)_k}{(1/2)_k} I$ ($4^k/\binom{2k}{k}$ for $d = 2$ and $2k+1$ for $d = 3$).
3. **Complete Classification of Noncommutative Quadratics (Theorem 1.3):**
   - A polynomial $p \in \mathbb{C}\langle x, y\rangle_{\le 2}$ admits a finite constant $C(p)$ across all $n \ge 1$ if and only if either $\kappa = 0$ (universal bounds $33 + 16\sqrt{2} < 56$ real and $65 + 32\sqrt{2} < 111$ complex) or $\kappa \neq 0$ and $q_2(x, y)$ is not of the form $\lambda(\alpha x + \beta y)^2$ with $\lambda \in \mathbb{C}, (\alpha,\beta) \in \mathbb{R}^2$, proved via the sharp convex-set product constant $3 + 2\sqrt{2}$.
4. **Three and More Matrices (Theorem 1.4):**
   - Under convexity of $W(A_1,\dots,A_m)$, $\|\sum_{k=1}^m A_k^2 - I\| \le (2m - 1) \sup_W |\|v\|_2^2 - 1|$ holds with exact sharp constant $2m - 1$.
   - Exact phase transition for $m = 3$: $+\infty$ at $n = 2$ (Pauli $S^2$) versus exact sharp constant $5$ for all $n \ge 3$.
   - Exact $4 \times 4$ Dirac dichotomy: $W(\gamma_1,\dots,\gamma_4) = \overline{B}^4$ achieves sharp $7$, whereas $W(\gamma_1,\dots,\gamma_5) = S^4$ gives an infinite obstruction at $m = 5$.
   - General $\mathfrak{su}(n)$ Casimir obstruction for every $n \ge 2$ at $m = n^2 - 1$ with exact gap $n - 1$.

## Verification Tier (L1 + L2)

- `verify/verify_zero_float.py`: AST-pure `(0, 0, 0)` exact rational (`fractions.Fraction`) certificate.
- `verify/hp_check.py`: 50-digit `mpmath` verification of the Jacobi Lambert identity, sharpness convergence, Daleckii-Krein bounds, and Pochhammer identities.
- `tests/test_crouzeix12.py`: `pytest -W error` suite with adversarial randomized checks.
- `lean/JointNR/Basic.lean`: Pure `Init`-only Lean 4.36.0 formalization of 23 core algebraic and combinatorial identities (`-DwarningAsError=true`, zero `sorry`, zero `native_decide`, zero `Classical.choice`, axioms contained in `{propext, Quot.sound}`).
- `paper/main.tex` and `paper/main.pdf`: Full analytic proofs (zero LaTeX warnings, zero overfull/underfull boxes).

## Running Verification

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean -DwarningAsError=true JointNR/AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
