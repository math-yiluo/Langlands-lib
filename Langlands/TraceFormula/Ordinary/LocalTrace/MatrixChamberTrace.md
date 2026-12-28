# Operator weights at finite level

Arthur, *On the transfer of distributions: weighted orbital integrals*, §4,
p. 41, takes the tensor product of the local operators in a common chamber,
forms the weighted sum and passes to the limit before applying the trace in
(4.3). This module derives the finite matrix version of that calculation
from `WeightedCharacter.banachWeight` and `ChamberTrace.weighted_pair`.

`MatrixChamber R a m` consists of complex square matrices $C_S(\Lambda)$
indexed by a finite basis `m`, with the following hypotheses near zero.
Each chamber is smooth, adjacent chambers agree along their common wall,
and $C_S(0)=1$ for each relevant $S$. These are hypotheses on the matrices.
The module does not construct local intertwining operators or show that an
induced representation admits a particular finite-level realization.

For a root set and Levi space, `tendsto_operatorWeight` gives convergence
in the entrywise maximum norm to `operatorWeight`, written $W(C)$, of

$$
  \sum_{S\in\mathcal P} \theta_S(\Lambda)^{-1} C_S(\Lambda)
$$

through the common domain of all fractions. This follows by applying the
Banach-valued smooth extension theorem and identifying the resulting limit
with `limUnder`. For any test matrix $A$, `tested` forms the chamber traces
$\operatorname{tr}(C_S(\Lambda)A)$. The proof multiplies the scalar family
by a single smooth cutoff equal to one near zero. Its support lies in the
region of smoothness and wall agreement, giving a global family with the
same germ. The linear functional $X\mapsto\operatorname{tr}(XA)$ is
continuous by finite dimensionality. Applying it to the operator limit and
moving it through the finite sum proves `hasWeight_tested`. Uniqueness of
the scalar weight gives `weighted_tested`.

The family `tensor` takes the Kronecker product in each chamber. It is smooth
by continuity and bilinearity of this operation. The Kronecker multiplication
and trace identities identify its trace against $A\otimes B$ with the product
of the two scalar families. Thus `hasWeight_tensor` computes the common
chamber limit as $\operatorname{tr}(W(C\otimes D)(A\otimes B))$ in any rank.
Both test matrices enter linearly. For a conjugated second test its actual
operator must be supplied as $B$.

In relative rank one `trace_tensor` evaluates this limit as

$$
 \operatorname{tr}(W(C)A)\operatorname{tr}(B)
 +\operatorname{tr}(A)\operatorname{tr}(W(D)B)
$$

by the scalar product rule. Taking $A$ and $B$ to be matrix units recovers
every entry and proves `operatorWeight_tensor`, namely
$W(C\otimes D)=W(C)\otimes 1+1\otimes W(D)$.
