# The ordered expansion on the standard blocks

`BlockExpansionStatement` is a finite-block formulation of Müller–Wakatsuki, §§7–8, pp. 11–13, in particular Theorem 8.1 and its proof. The identity twist gives the ordered expansion of Finis–Lapid–Müller, §§2.3–2.4, pp. 179–182, Theorem 2. The use of joint submodules and the choice of a basis for the quotient volume specify how the formulas are interpreted in the Library.

## Induction and geometry

Over a number field take embeddings $M\to L\to G$, an automorphism $\theta$ restricting to $e$ on $L$, split components for the three groups and a base parabolic $P$ with Levi $M$. The split component of $G$ is specified inside $L$. There must be a $\theta$-stable parabolic with Levi $L$ and a parabolic of $L$ with Levi $M$. `ParabolicModels` supplies compatible inducing presentations and actions at all ordinary parabolics with Levi $M$. Fix a finite real basis of the height space of $M$ and a compact open finite level contained in the specified adelic compact.

The conclusion supplies ordinary coroots for the finite set of positive reduced labels, common parameter charts, normalized directions for any such coroots, finite dimensionality of the joint blocks of each occurring label, and analytic realizations of the standard operators on these blocks. See [StandardBlockGerms](StandardBlockGerms.md) for the exact agreement with the full imaginary family.

For each choice of ordinary coroots `ForTwist` uses their images in the height space of $L$ modulo the central heights of $G$ and the range of $e-1$ on heights. Its dimension is $m$. The comparison `Volumes` identifies these vectors with the averaged projections on the fixed relative space and compares the absolute determinants. Every reference basis $u$ of the quotient specifies a volume by declaring its parallelepiped to have volume one. The statement gives refinements $r(Q)\subseteq Q$ and bases $w_Q$ of projected simple coroots for all stable outer parabolics $Q$ as in [InducedCorootFan](InducedCorootFan.md). It requires a generic displacement and a unique simultaneous selector for every such displacement. That same selector works for all blocks, all standard families and all parameters. Its oriented pairs are constrained by [ProjectedWalls](ProjectedWalls.md).

## Operator identity

Write $T_{Q|R}(z)$ for the block map from $R$ to $Q$. The chamber sum uses the family

$$F_Q(\Lambda)=T_{P|r(Q)}(z)\,T_{r(Q)|P}(z+\Lambda)$$

with the shift pulled back from the quotient. Its weight is $|\det_u(w_Q)|/\prod_k\Lambda(w_{Q,k})$ in quotient coordinates. The filter of approach to zero avoiding the denominator walls is required to be nontrivial. For any refinements and simple bases as above, `OnAxis` asserts at **every imaginary** $z$ that the limit is

$$\sum_\beta \frac{\operatorname{vol}_u(\beta)}{m!}\,\Delta_{X(\beta)}(z).$$

Here the ordered tuples retain the original coroot labels and must form bases after projection. For pairs $(Q_k,R_k)$ in the selected order, the chain starts on the left with $T_{P|Q_1}$, differentiates $T_{Q_k|R_k}$ in the single complex coroot coordinate, inserts $T_{R_k|Q_{k+1}}$ between successive derivatives and ends with $T_{R_m|P}$. Undifferentiated maps are evaluated at $z$. The derivative uses the line through the real-valued normalized direction for that label. The sum is analytic near $z$ in the chosen chart and equals the identity when $m=0$.

At the pullback of $i\ell$ for real quotient parameter $\ell$, `OnAxis` also identifies each term with the product of individually transported factors with arguments $i\ell(\beta_k)$ and gives the limit in those coordinates. The identity automorphism acts trivially on heights, leaves every outer parabolic stable and imposes only the central quotient. The statement includes `ForTwist` for this case with the same ordinary data. No growth estimate, summation over spectral types or integration is asserted.
