# Spectra on adjoint multiplicity factors

For the endoscopic sign argument in Arthur, *The endoscopic classification of representations* (2013), §4.6, pp. 225–226, one uses the $+1$ eigenspaces of the multiplicity actions of a semisimple element. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149. `AdjointSpectrumStatement` derives the eigenbasis input of `EndoscopicSign.Restriction` from semisimplicity of that element in the original matrix group.

The first assertion treats any injective linear map from a complex coordinate space to square matrices, intertwining $t$ on the source with conjugation by $s$ on the target. If $s$ is semisimple, so is $t$, and $t$ admits a `Spectrum`, an invertible matrix of eigenvectors together with the corresponding list of eigenvalues.

The second assertion starts from an adjoint basis for a parameter and a semisimple element $s$ of its centralizer. It gives a `Spectrum` for every matrix $\lambda_k(s)$ in that basis. There is no restriction to indices with a particular central sign or root number. The comparison with the Lie algebra of an endoscopic group is a separate step.
