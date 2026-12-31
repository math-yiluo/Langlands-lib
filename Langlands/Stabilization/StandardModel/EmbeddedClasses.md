# Full elliptic classes with embedded data

`Langlands.Stabilization.StandardModel.EmbeddedClassesStatement` combines the product construction of Arthur, *The Endoscopic Classification of Representations*, §1.4, pp. 36–37, (1.4.11), with the changes of index in §4.4, pp. 193–196, (4.4.5)–(4.4.8). See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 125–127, (5.6.10)–(5.6.23). This formulation includes the principal class whenever present.

Assume the full class, parameter datum, stabilizer, orbit and quotient statements. Work in a reductive matrix model with preconnected parameter image over the identity and a continuous homomorphic section in the sense of `ParameterDatum.Split`. In each component of a barred realization $B$ take a finite list of elliptic representatives for conjugation by the identity component. Assume that the translated lift $s_\psi t$ is semisimple whenever the projection of $t$ is elliptic.

`EmbeddedClasses.Family` chooses finitely many $t$ in the parameter centralizer whose projections represent the full elliptic conjugacy classes exactly once. Each `Entry` gives an elliptic standard datum with defining element $s_\psi t$. Its extension is the product of the connected dual centralizer of this element and the parameter image. The parameter lands in this extension, and the translated lift commutes with its matrix entries.

The entry retains the outer stabilizer projection and both stages of the quotient for the lifted centralizer. It identifies the barred automorphism index with the outer group order. The comparison also supplies the fixed-centre index and the lifted component count. `Family.orbitDatum` retrieves the resulting diagram at the original projected representative.
