# Semisimple elements of connected matrix groups lie in maximal tori

The module `Langlands.Stabilization.StandardModel.MatrixSemisimpleTorus` states that every semisimple element of a connected linear algebraic group over $\mathbb C$, realized as a subgroup of $\mathrm{GL}_n(\mathbb C)$ (`ComplexGL n`), lies in a maximal torus of that group.

## Statement

`MatrixSemisimpleMaximalTorusStatement`: let $G\subseteq\mathrm{GL}_n(\mathbb C)$ be a subgroup that is Zariski closed (`Algebraic G`, from `Langlands.Stabilization.StandardModel.SigmaData`) and connected in the classical topology of $\mathrm{GL}_n(\mathbb C)$. If $g\in G$ is semisimple, i.e. the linear endomorphism $x\mapsto gx$ of $\mathbb C^n$ (`Matrix.toLin' g.val`) is semisimple (`Module.End.IsSemisimple`, equivalently diagonalizable over $\mathbb C$), then there is a subgroup $S$ with `IsMaximalMatrixTorus G S` and $g\in S$.

`IsMaximalMatrixTorus` is the matrix description of a maximal torus of $G$ from `Langlands.Stabilization.StandardModel.MatrixTorusConjugacy`: a subgroup that is, after conjugation by a fixed matrix, the image of $(\mathbb C^\times)^r$ under diagonal characters, contained in $G$ and maximal among such subgroups of $G$. As explained on the page of that module, these subgroups are exactly the maximal tori of $G$ in the usual sense.

## Mathematical origin

* A Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$ that is connected in the classical topology is connected in the Zariski topology, because the Zariski topology is coarser. So $G$ is a connected linear algebraic group over $\mathbb C$, and an element of $G$ is semisimple in the sense of the Jordan decomposition exactly when it is a diagonalizable matrix.
* Borel, *Linear Algebraic Groups*, second enlarged edition (1991), Theorem 11.10, p. 151: for a connected linear algebraic group $G$ over an algebraically closed field and a maximal torus $T$ of $G$, the union of the conjugates of $T$ is the set $G_s$ of semisimple elements of $G$. A conjugate $xTx^{-1}$ ($x\in G$) is again a maximal torus of $G$, which gives the statement.

The module states the theorem and does not prove it.
