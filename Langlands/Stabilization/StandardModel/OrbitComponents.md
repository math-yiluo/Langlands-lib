# Subgroup indices and the kernel of the connected quotient

`OrbitComponentsStatement` gives the group calculation underlying the simplification of the endoscopic coefficient in Arthur, *The endoscopic classification of representations* (2013), §4.4, pp. 195–196, between (4.4.7) and (4.4.8). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.6, pp. 126–127, (5.6.19)–(5.6.23).

Let $K$ be a matrix group and $K^0\le J\le K$. Write $C=\pi_0(K)$, and let $A$ be the image of `project`, the projection $J\to C$. Then $J^0=K^0$, $|A|=|\pi_0(J)|$ and $[C:A]=[K:J]$.

Let $Q$ be a `Barred` realization of $J/Z$ with group $H$ and projection $p$. The map `centre` sends $\ker p$ to $A$ by taking components. Denote it by $j$. The statement gives

$$ |\pi_0(H)|=[A:j(\ker p)] $$

and a surjective regular homomorphism $K^0\to H^0$ with central kernel of order $|\ker j|$. Cardinalities and indices have the `Nat.card` convention, including zero for infinite sets.

For the endoscopic calculation $K$ is the full centralizer of a representative in the barred group. The two subgroups to consider are the centralizer in the ambient identity component and the intersection with the endoscopic dual group in this realization. The second supplies $J$ for the quotient by the fixed centre. The result applies given the inclusions and the quotient realization. It does not assume the numerical relation of the connected constants.
