# Exponential lower bounds for the stability version of degeneracy

Zenodo: [doi:10.5281/zenodo.24726582](https://doi.org/10.5281/zenodo.24726582) (all versions).

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Summary
For the class $\mathcal{C}_t$ of nonempty simple graphs with no induced $K_{t, t}$ and no induced proper subdivision of $K_t$, define $C(t) = \sup_{G \in \mathcal{C}_t} \min_v \alpha(G[N(v)])$. We prove:
- **Golden-ratio bound ($t \ge 18$):** $C(t) \ge \lceil \lfloor \varphi^t / 16 \rfloor / (2 \varphi^2) \rceil$ ($\varphi = (1 + \sqrt{5}) / 2$), ruling out any polynomial upper bound in $t$.
- **Dyadic bound ($t \ge 16$):** $C(t) \ge \lceil t 2^{\lfloor t / 2 \rfloor} / 12 \rceil$.
- **Small parameters and structural invariance:** $C(2) = 1$, $C(t) \ge 2 t - 2$ for $t \ge 3$ via $C_5$ independent blow-ups, and clique-blow-up invariance of $\mathcal{C}_t$ and $\ell(G)$.

## Contents
- `main.tex`, [`main.pdf`](main.pdf) — manuscript source and compiled PDF
- `figures/` — three vector PDF figures
- `explore.py`, `audit.py`, `verify_independent.py` — standalone exact-arithmetic, isomorphism-oracle, and 1,252-graph atlas verification scripts
- `LICENSE`, `SHA256SUMS`

## Reproducing checks
```bash
python explore.py
python audit.py
pdflatex main.tex && pdflatex main.tex
```
