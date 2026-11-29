# References

## Vertex-Minor Ramsey Numbers & Universality

1. **R. Ascoli, B. Frederickson, S. Frederickson, C. McFarland, and L. Post**,
   *Almost all graphs are vertex-minor universal*,
   LIPIcs APPROX/RANDOM 2026,
   [DOI:10.4230/LIPIcs.APPROX/RANDOM.2026.38](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.38) /
   [arXiv:2602.09049](https://arxiv.org/abs/2602.09049).
   *(Introduces $R_{\mathrm{vm}}(k)$ and proves $\Omega(k^2) \le R_{\mathrm{vm}}(k) \le 2^k - 1$.)*

2. **Vertex-minor Ramsey numbers: exact values and extremal structure** (April 2026),
   [arXiv:2604.13434](https://arxiv.org/abs/2604.13434).
   *(Establishes $R_{\mathrm{vm}}(4) = 11 < 2^4 - 1 = 15$ and classifies all extremal $10$-vertex graphs.)*

## Local Complementation, Graph States & Interlace Polynomials

3. **D. Cattaneo and S. Perdrix**,
   *Minimum degree up to local complementation: bounds, parameterized complexity, and exact algorithms*,
   ISAAC 2015,
   [arXiv:1503.04702](https://arxiv.org/abs/1503.04702).
   *(Proves $\delta_{\mathrm{LC}}(G) \le \frac{3}{8}n + o(n)$, which directly implies $R_{\mathrm{vm}}(k) \le (1.6 + o(1))^k$.)*

4. **M. Van den Nest, J. Dehaene, and B. De Moor**,
   *Graphical description of the action of local Clifford transformations on graph states*,
   Physical Review A **69** (2004), 022316.
   *(Establishes equivalence between local Clifford operations on graph states and local complementation.)*

5. **M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, and H.-J. Briegel**,
   *Entanglement in graph states and its applications*,
   in *Quantum Computers, Algorithms and Chaos*, IOS Press (2006).
   *(Standard reference on Pauli measurements on graph states and vertex deletions.)*

6. **M. G. Parker, C. Riera, and L. E. Danielsen**,
   *One and two-variable interlace polynomials: a spectral interpretation*,
   [PDF](https://scispace.com/pdf/one-and-two-variable-interlace-polynomials-a-spectral-3rnnhba3o4.pdf).
   *(Spectral characterization $\deg Q(G) = \max_{G' \sim_{\mathrm{LC}} G} \alpha(G')$.)*

## Quantum & Quaternary Coding Theory Bounds

7. **E. M. Rains**,
   *Quantum shadow enumerators*,
   IEEE Transactions on Information Theory **45**(7) (1999), 2361–2366,
   [arXiv:quant-ph/9611001](https://arxiv.org/abs/quant-ph/9611001).
   *(Proves any quantum code of length $n$ corrects at most $\lfloor (n+1)/6 \rfloor$ errors, giving $d \le 2\lfloor(n+1)/6\rfloor + 2$.)*

8. **M. J. Aaltonen**,
   *A new upper bound on nonbinary block codes*,
   Discrete Mathematics **83**(2) (1990), 139–160
   (cited in [MIT LIDS coding bounds notes](https://people.lids.mit.edu/yp/homepage/data/pentabounds.pdf)).
   *(Establishes the nonbinary first linear programming / MRRW1 bound; at $q=4, R=1/2$ this gives $\delta^* \approx 0.316100$.)*
