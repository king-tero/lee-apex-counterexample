# A counterexample to Lee's conjecture on apex hypergraphs

[![Verify the article package](https://github.com/king-tero/lee-apex-counterexample/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/lee-apex-counterexample/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25505126.svg)](https://doi.org/10.5281/zenodo.25505126)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25505126`](https://doi.org/10.5281/zenodo.25505126) · **certXiv:** [certxiv:2612.00159](https://certxiv.org/abs/certxiv:2612.00159)

[Article](apex.pdf) · [LaTeX](apex.tex) · [Lean statements](validation/report/statements.txt) · [Claim map](validation/claims.json) · [Reproduction](validation/README.md)

## What is proved

Take a loose triangle $F$ with four vertices in each edge. Each pair of edges meets in a different singleton. For each of $t$ new vertices, add that vertex to each of the three edges, giving a 5-uniform hypergraph $F(t)$. The number of edges in an $n$-vertex host avoiding it satisfies

$$
\mathrm{ex}(n,F(t)) \le \frac{(t-1)^{1/3}n^{14/3}+84n^4}{120}.
$$

For $3376\le t\le n$ the matching lower bound is $t^{1/3}n^{14/3}/48000$. For each fixed positive $t$, dividing the upper bound by $n^{33/7}$ gives a ratio tending to zero. The gap is $1/21$ in the exponent. This contradicts [Hyunwoo Lee's Conjecture 6.4](https://arxiv.org/pdf/2509.08680v2#page=20) and [Chen, Liu, Yang and Ye's Conjecture 1.2](https://arxiv.org/pdf/2510.07997v3#page=2) even with a lower constant chosen separately for each $t$.

The proof exchanges two vertices of an ordered edge to cancel the bias in a weighted count. The resulting moment inequality also gives the Sidorenko inequality for $F(t)$ when $t\ge 2$ and an explicit lower bound on labelled injective copies.

## Context and scope

[Nie and Spiro](https://arxiv.org/pdf/2309.12873v2#page=6) proved the base exponent $s(F)=7/2$. The lower power for sufficiently large fixed $t$ follows from [Chen, Liu, Yang and Ye, Theorem 1.3](https://arxiv.org/pdf/2510.07997v3#page=2). The construction here gives explicit constants and uniform dependence on $t$. The least sufficient $t$ remains open.

For a different base, the three-uniform loose triangle, averaging [the triforce density theorem of Fox et al.](https://arxiv.org/pdf/1903.04863#page=3) over vertex links already gives a qualitative failure of the proposed order. Section 1 explains this deduction. Its exact exponent remains open.

## Verification

The [statements](lean/Statements.lean) and [printed output](validation/report/statements.txt) show the precise quantifiers and types. In particular, the nine base images and the apices are disjoint injections. The extremal number is the maximum over all admissible hosts and the comparison exponent is a supremum of log-density ratios.

| Manuscript | Lean declarations in `Apex` |
|---|---|
| Theorem 1, upper and lower bounds | `finite_bound`, `lower` |
| Corollary 2, fixed power saving and failure of the prediction | `exponent_gap`, `vanishing`, `counterexample` |
| Theorem 3, real moments | `fractional` |
| Corollary 4, homomorphisms and labelled embeddings | `sidorenko_cone`, `supersaturation` |
| Lemmas 5 and 6, independence and marked fibres | `restrict_surjective`, `uniform_image`, `centered_failure` |
| Section 4, the exponent of the base | `sidorenko_exact` |

The [geometric modules](lean/Apex/Geometry) adapt the author's [affine degree arguments](https://doi.org/10.5281/zenodo.25502630). They prove the component and finite-point bounds used in the construction from Mathlib. The formalization covers the numbered results above. The literature comparison for the three-uniform base is separate.

Run from the extracted directory with Python 3.8 or newer, Bash and Elan.

~~~sh
sha256sum -c SHA256SUMS
python3 -B -O verify.py | cmp verify.log -
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean
~~~

The project uses Lean 4.34.1 and a pinned Mathlib. All 182 theorem targets use only standard axioms. The [validation directory](validation/README.md) includes a compressed proof export and instructions to check its contents with three external checkers. Each checker also runs on a deliberately damaged proof as a negative control.

The optional [Python tests](verify.py) check the base exponent on every labelled 4-graph of orders four to six, apex homomorphisms for every labelled 5-graph of order six, and selected inequalities involving complete hosts, integer grids and palette sizes. To reproduce the article run pdfLaTeX three times on `apex.tex` with `SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC`.

## Disclosure and license

The author used AI in the research, Lean formalization, verification and writing of this work.

[Apache License 2.0](LICENSE)
