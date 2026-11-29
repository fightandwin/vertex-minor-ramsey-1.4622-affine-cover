# Improved Exponential Upper Bounds on Vertex-Minor Ramsey Numbers

This repository accompanies the short note *Improved Exponential Upper Bounds on Vertex-Minor Ramsey Numbers via Quantum Stabilizer Code Distance* and provides a machine-checked Lean 4 verification of the graph-state encoding and distance-to-Ramsey recursion.

## 1. Background

Let $G = (V, E)$ be a simple undirected graph. **Local complementation** at a vertex $v \in V$ complements the subgraph induced by the open neighborhood $N_G(v)$. A graph $H$ is a **vertex-minor** of $G$ ($H \le_{\mathrm{vm}} G$) if $H$ can be obtained from $G$ by a sequence of local complementations and vertex deletions.

The **vertex-minor Ramsey number** $R_{\mathrm{vm}}(k)$ is the smallest integer $n$ such that every $n$-vertex simple graph contains the edgeless graph $E_k$ on $k$ vertices as a vertex-minor (equivalently, every $n$-vertex graph $G$ has a locally equivalent graph $G' \sim_{\mathrm{LC}} G$ with independence number $\alpha(G') \ge k$).

Introduced by Ascoli, Frederickson, Frederickson, McFarland, and Post ([arXiv:2602.09049](https://arxiv.org/abs/2602.09049); [APPROX/RANDOM 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.38)) and further investigated in [arXiv:2604.13434](https://arxiv.org/abs/2604.13434), the published general bounds are:

$$\Omega(k^2) \;\le\; R_{\mathrm{vm}}(k) \;\le\; 2^k - 1.$$

## 2. Main Results

By combining a direct Pauli-$Z$ measurement vertex-isolation reduction on graph states with classical upper bounds on the minimum distance of self-dual additive quaternary codes ($[[n,0,d]]$ quantum stabilizer codes), we obtain:

1. **Explicit non-asymptotic bound (via Rains 1999):** For every $k \ge 1$,
   $$R_{\mathrm{vm}}(k) \;\le\; \left\lceil 8 \cdot \left(\frac{3}{2}\right)^{k-1} \right\rceil - 7.$$
2. **Asymptotic bound (via Aaltonen 1990):** For every $\varepsilon > 0$ and sufficiently large $k$,
   $$R_{\mathrm{vm}}(k) \;\le\; (1.462201\ldots + \varepsilon)^k,$$
   where $\delta^* \approx 0.316100$ is the unique root in $(0, 3/4)$ of the quaternary first linear programming bound $R_{\mathrm{LP1}}(4, \delta) = 1/2$, and $\frac{1}{1-\delta^*} \approx 1.462201$.
3. **Interlace polynomial corollary:** Every $n$-vertex simple graph $G$ satisfies
   $$\deg Q(G) = \max_{G' \sim_{\mathrm{LC}} G} \alpha(G') \;\ge\; (1.824345 - o(1))\log_2 n.$$

### Comparison of General Upper Bounds

| Source / Distance Input | Code / Local Degree Bound | Upper Bound on $R_{\mathrm{vm}}(k)$ | $\deg Q(G)$ Lower Bound |
| :--- | :--- | :--- | :--- |
| Published baseline ([arXiv:2602.09049](https://arxiv.org/abs/2602.09049), [arXiv:2604.13434](https://arxiv.org/abs/2604.13434)) | Direct induction | $2^k - 1$ | $\log_2(n+1)$ |
| Cattaneo–Perdrix ([arXiv:1503.04702](https://arxiv.org/abs/1503.04702)) | $\delta_{\mathrm{LC}}(G) \le \frac{3}{8}n + o(n)$ | $(1.6 + o(1))^k$ | $(1.4748 - o(1))\log_2 n$ |
| Rains ([arXiv:quant-ph/9611001](https://arxiv.org/abs/quant-ph/9611001)) | $d \le 2\lfloor(n+1)/6\rfloor + 2$ | $\lceil 8 \cdot (1.5)^{k-1}\rceil - 7$ | $1.7095\log_2 n - O(1)$ |
| Aaltonen (1990) | $d \le (0.316100 + o(1))n$ | $(1.462201 + o(1))^k$ | $(1.824345 - o(1))\log_2 n$ |

## 3. Scope of Contribution & External Classical Dependencies

To keep attribution and formal auditability completely transparent:

- **What this work contributes:**
  - Formalizing the direct Pauli-$Z$ isolation reduction from any weight-$w$ nonzero stabilizer of the graph-state code $C(G) = \mathrm{rowspan}([I_n \mid A_G])$ to a vertex-minor on $n - w + 1$ vertices containing an isolated vertex.
  - Deriving the explicit non-asymptotic $(1.5)^k$ bound and the asymptotic $(1.462201 + o(1))^k$ bound on $R_{\mathrm{vm}}(k)$, improving the published $2^k - 1$ baseline.
  - Machine-checking the graph-state encoding (`|C(G)| = 2^n`, XOR-closure) and exact integer/rational recursion proofs in `Proof.lean` with zero `sorry` and zero global `axiom`.
- **Classical external theorems parameterized as explicit hypotheses in `Proof.lean`:**
  1. `VertexMinorIndepSpec`: Graph-state Pauli-$Z$ measurement $\leftrightarrow$ vertex-minor vertex isolation (Van den Nest–Dehaene–De Moor 2004; Hein et al. 2006).
  2. `RainsShadowHypothesis`: Quantum shadow bound $d \le 2\lfloor(n+1)/6\rfloor + 2$ (Rains 1999).
  3. `AsymptoticDistanceBound`: Quaternary first linear programming (MRRW1) bound at rate $1/2$, $\delta^* \approx 0.316100$ (Aaltonen 1990).

## 4. How to Verify `Proof.lean`

- **Browser (no local installation):** Paste `Proof.lean` into [Lean 4 Web](https://live.lean-lang.org/) with `Latest Mathlib` (`v4.37.0-rc1`) and verify `0 errors`, `0 warnings`, and standard `#print axioms` output (`propext`, `Classical.choice`, `Quot.sound`).
- **Local Lean 4 + Mathlib project:** Place `Proof.lean` and `lean-toolchain` inside a Mathlib4 project matching `leanprover/lean4:v4.37.0-rc1` and run `lake env lean Proof.lean`.

## 5. Repository Contents

- `README.md` — Overview, main bounds, contribution boundaries, and verification instructions.
- `Proof.lean` — Self-contained Mathlib Lean 4 formalization (`0 sorry`, `0 axiom`, `#print axioms` included).
- `lean-toolchain` — Verified Lean 4 toolchain version (`leanprover/lean4:v4.37.0-rc1`).
- `REFERENCES.md` — Full bibliography with links to primary sources.
