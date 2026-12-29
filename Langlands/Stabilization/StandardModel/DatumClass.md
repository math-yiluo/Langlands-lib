# The component of an embedded standard datum

Arthur, *The endoscopic classification of representations* (2013), §1.4, p. 32 and §4.1, pp. 168–169, uses the quotient $\mathcal S_\psi=S_\psi/(S_\psi^0 Z(\widehat G)^{\Gamma_F})$. In the sign comparison of §4.6, pp. 225–227, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, the class of the endoscopic element enters the argument of the ambient sign. `DatumClassStatement` justifies this class in the embedded model.

Suppose $\psi$ factors through the subgroup of a standard datum $D$. A representative $s\in S_\psi$ is **adjusted** if it differs from $D.s$ by a factor in the dual centre and commutes with the matrix coordinate of every element of the endoscopic extension. `DatumSign.HasClass D ψ x` means that $x$ is the image of an adjusted representative in $\mathcal S_\psi$.

There exists a unique such component. If $\psi$ projects onto the Weil group, every representative of $D.s$ in $S_\psi$ up to the dual centre is already adjusted. Independently, if the dual centre acts semisimply in the chosen matrix model (`CenterSemisimple`), every such representative acts semisimply. Uniqueness concerns a fixed embedded datum and parameter. It does not identify components attached to arbitrary conjugate embeddings.
