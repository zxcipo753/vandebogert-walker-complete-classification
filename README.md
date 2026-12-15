# Complete Classification of Local Rings Satisfying the VandeBogert--Walker Koszul Equality Property

Peiwei Wu and Qian Peng

## Overview

This repository accompanies the preprint *Complete Classification of Local Rings Satisfying the VandeBogert--Walker Koszul Equality Property* (`main.tex`, `main.pdf`).

Let $(R, \mathfrak{m}, k)$ be a commutative Noetherian local ring of Krull dimension $d \ge 0$. A bounded complex of finite free $R$-modules concentrated in degrees $0, \dots, d$ is called *tiny* if its homology has finite length and is nonzero in at least one degree. We say that $R$ satisfies the VandeBogert--Walker Koszul equality property $(\mathrm{VW})$ if every tiny complex over $R$ of total rank $2^d$ is isomorphic (equivalently, homotopy equivalent or quasi-isomorphic) to a Koszul complex on a system of parameters.

### Main Results

1. **Dimensions $d \in \{0, 1\}$ (Unconditional):** Every local ring of dimension $0$ or $1$ satisfies $(\mathrm{VW})$.
2. **Dimensions $d \ge 3$ (Exact Cohen--Macaulay Characterization):** A local ring $R$ of dimension $d \ge 3$ satisfies $(\mathrm{VW})$ if and only if $R$ is Cohen--Macaulay. Failure for all non-Cohen--Macaulay rings in $d \ge 3$ (and all depth-$0$ rings in $d \ge 2$) is established uniformly across all characteristics via an explicit exterior-algebra perturbation $\partial' = \partial + \mathbf{v} \wedge (\iota_{e_2^*} \circ \iota_{e_1^*})$ of a Koszul complex.
3. **Dimension $d = 2$ (Exact Dichotomy and the $\mathbb{F}_2$ Fiber-Product Class):**
   - Every $2$-dimensional local ring of depth $0$ fails $(\mathrm{VW})$.
   - For a $2$-dimensional local ring $R$ of depth $1$ with punctured-spectrum ring of global sections $S = \Gamma(\operatorname{Spec}(R) \setminus \{\mathfrak{m}\}, \mathcal{O}_R)$, every tiny complex $P$ of total rank $4$ carries a canonical quasi-isomorphism invariant $\omega(P) \in S^\times / R^\times$ (realizing every coset) that vanishes if and only if $P$ is Koszul.
   - Consequently, a $2$-dimensional local ring $R$ satisfies $(\mathrm{VW})$ if and only if either $R$ is Cohen--Macaulay, or $\operatorname{depth} R = 1$ and $S^\times = R^\times$, equivalently $\widehat{R} \cong \widehat{S}_1 \times_{\mathbb{F}_2} \cdots \times_{\mathbb{F}_2} \widehat{S}_r$ ($r \ge 2$) for $2$-dimensional complete Cohen--Macaulay local rings $\widehat{S}_i$ with residue field $\mathbb{F}_2$.
   - Explicit non-Cohen--Macaulay local rings satisfying $(\mathrm{VW})$ exist in equicharacteristic $2$, mixed characteristic $(0, 2)$, and as non-complete $2$-dimensional Noetherian local domains of depth $1$.
4. **Sharp Cohen--Macaulay Criterion ($d \ge 2$):** If $d \ge 3$, $k \not\cong \mathbb{F}_2$, $R$ is analytically irreducible (in particular, any Henselian or complete local domain), $\operatorname{depth} R = 0$, or $\mathfrak{m} H^1_{\mathfrak{m}}(R) \neq 0$, then $R$ satisfies $(\mathrm{VW})$ if and only if $R$ is Cohen--Macaulay.

## Repository Contents

- `main.tex` — LaTeX source of the preprint.
- `main.pdf` — Compiled PDF of the preprint.
- `verify/verify.py` — Standalone SymPy script verifying the symbolic exterior-algebra perturbation identities, local chain isomorphisms across charts ($d \in \{2, 3, 4, 5\}$), the $2 \times 2$ adjugate invariance of $\omega(P)$, and concrete matrix/polynomial realizations across all branches of the classification.
- `CITATION.cff`, `.zenodo.json` — Citation and archival metadata.

## Reproducing the Verification and PDF

```bash
python3 verify/verify.py
tectonic main.tex
```

## License

This work is released under the Creative Commons Attribution 4.0 International (CC BY 4.0) license.
