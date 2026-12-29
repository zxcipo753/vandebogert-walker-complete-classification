# Complete Classification of Local Rings Satisfying the VandeBogert--Walker Koszul Equality Property

**Peiwei Wu and Qian Peng**

v1.1.1 · December 15, 2026 · [Correspondence](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [Source](main.tex) · [Zenodo collection](https://doi.org/10.5281/zenodo.25225510)

The [archived manuscript](https://doi.org/10.5281/zenodo.25226344) is the v1.1.0 baseline. This revision adds the first stage of the Lean 4 formalization and describes its scope.

## Overview

This repository accompanies the preprint *Complete Classification of Local Rings Satisfying the VandeBogert--Walker Koszul Equality Property* (`main.tex`, `main.pdf`).

Let $(R, \mathfrak{m}, k)$ be a commutative Noetherian local ring of Krull dimension $d \ge 0$. A bounded complex of finite free $R$-modules concentrated in degrees $0, \dots, d$ is called *tiny* if its homology has finite length and is nonzero in at least one degree. We say that $R$ satisfies the VandeBogert--Walker Koszul equality property $(\mathrm{VW})$ if every tiny complex over $R$ of total rank $2^d$ is isomorphic (equivalently, homotopy equivalent or quasi-isomorphic) to a Koszul complex on a system of parameters.

### Main Results

1. **Dimensions zero and one.** Every local ring of dimension $0$ or $1$ satisfies $(\mathrm{VW})$.
2. **Dimensions at least three.** A local ring $R$ of dimension $d \ge 3$ satisfies $(\mathrm{VW})$ if and only if $R$ is Cohen--Macaulay. For every non-Cohen--Macaulay ring in this range and every depth-zero ring of dimension at least two, the proof constructs a counterexample by perturbing a Koszul differential to $\partial' = \partial + \mathbf{v} \wedge (\iota_{e_2^*} \circ \iota_{e_1^*})$.
3. **Dimension two.**
   - Every $2$-dimensional local ring of depth $0$ fails $(\mathrm{VW})$.
   - At depth one let $U = \operatorname{Spec}(R) \setminus \{\mathfrak m\}$ and $S = \Gamma(U,\mathcal O_U)$. Every tiny complex $P$ of total rank $4$ carries a canonical quasi-isomorphism invariant $\omega(P) \in S^\times/R^\times$. It equals $1$ exactly when $P$ is Koszul. Every class occurs.
   - A two-dimensional ring satisfies $(\mathrm{VW})$ if and only if it is Cohen--Macaulay or has depth one with $S^\times=R^\times$. The latter case is equivalent to $\widehat R \cong B_1 \times_{\mathbb F_2} \cdots \times_{\mathbb F_2} B_r$ for $r\ge 2$ complete two-dimensional Cohen--Macaulay local rings $B_i$ with residue field $\mathbb F_2$.
   - Explicit non-Cohen--Macaulay local rings satisfying $(\mathrm{VW})$ exist in equicharacteristic $2$, mixed characteristic $(0, 2)$, and as non-complete $2$-dimensional Noetherian local domains of depth $1$.
4. **Sharp Cohen--Macaulay criterion (Corollary B).** For $d \ge 2$, the property $(\mathrm{VW})$ is equivalent to Cohen--Macaulayness if any of the following holds.
   - $d \ge 3$ or $k \not\cong \mathbb{F}_2$.
   - $R$ is analytically irreducible, or $R$ is a Henselian local domain.
   - $\operatorname{depth} R = 0$, $\mathfrak{m} H^1_{\mathfrak{m}}(R) \neq 0$, or $R$ is not Buchsbaum.

In dimension two and depth one, Lemma 4.2 identifies $S^\times/R^\times$ with $\widehat S^\times/\widehat R^\times$ by the natural map. Here $\widehat S$ denotes the ring of sections on the punctured spectrum of $\widehat R$. The isomorphism requires no finiteness assumption on $S$.

## Repository Contents

- `main.tex` — LaTeX source of the preprint.
- `main.pdf` — Compiled PDF of the preprint.
- `verify/verify.py` — Standalone SymPy script for the finite checks below.
- `CITATION.cff`, `.zenodo.json` — Citation and archival metadata.

## Lean 4 formalization

The Stage 1 archive contains the formal proofs of Corollary C, Proposition D, Lemma 2.1, Theorems 3.1 and 3.2, and Lemmas 4.1–4.3. It covers Theorem A and Corollary B in all applicable dimensions through four, without a restriction on characteristic. In every dimension at least three it proves necessity of the Cohen–Macaulay condition. The non-Koszul witness is formalized for $d\le4$ or $\operatorname{depth} R<d$.

The [paper proof of sufficiency](https://doi.org/10.5281/zenodo.25223652) uses the authors' earlier equality theorem. The Lean proof establishes rigidity at full depth for positive $d$ and total rank at most $2^d$ if $b_1\le d$ or $b_{d-1}\le d$. The remaining step for $d\ge5$ is to show that a minimal free resolution in degrees $0,\ldots,d$ of a nonzero finite-length module over a local ring of dimension and depth $d$, with $b_1,b_{d-1}>d$, has total rank strictly greater than $2^d$. This includes excluding smaller totals after cancellation. The reduction in Lean does not establish this inequality.

### Offline checks

Place `VandeBogertWalker-lean4-stage1-v111.tar.gz` next to `main.tex`. Its SHA-256 is `d6782a0def46433025b1047939ed79420e6ae1381cd8383e23ac87e4e557f1cc`. With Python 3.12 or later and `shasum`, run the following from this directory. Extract into a new directory because the archive paths start at the bundle root.

```sh
set -eu
shasum -a 256 -c SHA256SUMS.txt
printf '%s  %s\n' 'd6782a0def46433025b1047939ed79420e6ae1381cd8383e23ac87e4e557f1cc' 'VandeBogertWalker-lean4-stage1-v111.tar.gz' | shasum -a 256 -c -
mkdir bundle
python3 -I -B -m tarfile --filter data -e VandeBogertWalker-lean4-stage1-v111.tar.gz bundle
(
  cd bundle
  shasum -a 256 -c SHA256SUMS
  python3 -I -B -W error check_scope.py ../main.tex --self-test
)
```

The static check verifies the manuscript binding, evidence files, theorem references and compressed export. See `bundle/SCOPE.md` for the correspondence with the paper and `bundle/README.md` for the pinned proof environment. The offline commands read the archived logs without repeating the kernel checks.

## Scope of the symbolic checks

**Part 1.** For $t=0$ and $2\le d\le5$, the script checks $(\partial')^2=0$ modulo the relations $zy_i=0$ and the entry $-y_2-z$. For $3\le d\le5$ and $1\le t<d$, it checks the total rank, unchanged first differential, entry $-z$, square of the perturbation, and both local formulas of Theorem 3.2. These nine pairs $(d,t)$ give 38 chart choices.

With $F=uz-\sum_{i=1}^t a_{0,i}y_i$, the script keeps $z$ independent and compares polynomial matrices over $\mathbb Z$ before imposing $F=0$. Write $N_W=W\wedge\pi$, $C=\pi(W)$ and $M=sI+N_W$. The checks include $(\partial')^2=-uF\pi$ and both orders of the product $M((s+C)I-N_W)=s(s+C)I$. The chain map calculation checks

$$
\partial M-M\partial'=
\begin{cases}
F e_d\wedge\pi & s=u,\quad W=-\sum_{i=1}^t a_{0,i}e_i\wedge e_d,\\
uF e_r\wedge\pi & s=y_r,\quad W=-\mathbf v\wedge e_r,\quad 1\le r<d.
\end{cases}
$$

The script also checks the inverse formula for $I+N_W/s$ and reduces the cleared chain equation modulo $F$. On the $y_r$ charts it checks that $u$ divides $C$ and uses only $s$ and $s+C$ as denominators.

**Part 2.** The script checks the two-by-two adjugate identity and factors the difference of the two columns in Proposition D. The proof uses the cover $D(a)\cup D(b)$ to deduce that the scalar factor vanishes.

**Part 3.** The examples test the following calculations.

- **3A** compares the residues modulo two of all 64 pairs of odd constants modulo 16.
- **3B** evaluates all 64 polynomials in $\mathbb F_2[x,y]$ of total degree at most two at $(0,0)$ and $(1,0)$. For the 16 giving $(1,1)$, it checks that $x(x+1)$ divides $f(x,0)-1$.
- **3C** checks $x(\alpha y)+y(\alpha x)=0$ and $\alpha(\alpha+1)=1$ over $\mathbb F_4$.
- **3D** checks $x(y^2+yz)+y^2x=0$ modulo $(z^2,xz)$ in characteristic two.
- **3E** checks only $xy+yx=0$ in $\mathbb F_2[x,y]$ on the first component.
- **3F–3H** check the gluing and maximal-ideal conditions on the matrix entries and the vanishing of successive matrix products for $(d,t)=(3,1),(3,2),(4,2)$. Test 3F also checks the coefficient relations, and 3H checks the specified entry of the second differential.

The manuscript proves exactness on the punctured spectrum, nonmembership in parameter ideals, invariance of the unit class and the classification. The script supplies finite checks of the calculations.

## Reproducing the checks and PDF

Use Python 3 with SymPy and assertions enabled, and Tectonic for the PDF.

```bash
python3 -I -B verify/verify.py
SOURCE_DATE_EPOCH=1797292800 tectonic main.tex
```

## License

This work is released under the Creative Commons Attribution 4.0 International (CC BY 4.0) license.
