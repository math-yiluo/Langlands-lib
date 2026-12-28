# Unitary parameter labels and invariant forms

`UnitaryLabelsStatement` supplies `AdjointTensors.Paired` and `AdjointTensors.Polarized` for two kinds of unitary parameter labels. It derives the required forms from the conjugate-dual matrices of the individual factors. The source is Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §2.2, pp. 11–13, (2.2.4)–(2.2.6) and the two Asai actions, and §5.8, pp. 140–142, (5.8.3)–(5.8.7), the discussion of types and Lemma 5.8.1, (5.8.9). This is the pairing calculation for those labels. It leaves the occurrence of the blocks and their assembly into the adjoint action separate.

## Actions

Fix a subgroup $H$ of index two in $\Gamma$ and $t\notin H$. A block has two matrix coordinates $g,u$ exchanged by the other coset. The representation `opposite` uses `UnitaryPairs.act` on two opposite rectangles, with interchange sign $\delta$ satisfying $\delta^2=1$. `rectangle` records this representation together with a slot $j$ of the plane powers of degrees $m,n$. Its plane degree is $m+n-2j$.

For one block repeated, `equal` restricts to pairs $(X,X)$ and reads the first coordinate. This is a signed Asai action in the coordinates of `UnitaryPairs.Diagonal`. `diagonal` uses the sign $\delta(-1)^j$ in slot $j$ of the equal degrees $m,m$. Here $\delta$ is the sign before accounting for the interchange on the plane powers, so in `StandardBlocks.Interchange` it includes both the ambient sign and the transpose sign on the multiplicity space. The factor $(-1)^j$ is the individual flip eigenvalue computed in `ArthurSlots`. As explained there, the parity of the input dimension mentioned on p. 142 does not determine that eigenvalue for every slot. The resulting plane degree $2(m-j)$ is even in every slot.

## Pairing and polarization

The inputs are `ClassicalLabels.SignRules`, `UnitaryDualityStatement` and `UnitaryPairsStatement`. For conjugate-dual blocks $a,a'$ the matrix $A$ satisfies

$$g_a(t^{-1}ht)^t A g_{a'}(h)=A\qquad(h\in H).$$

Here the superscript $t$ on a matrix denotes transpose. Matching both legs by such dualities gives invariant perfect pairings of the two rectangle labels at equal slots. A single duality gives the corresponding pairings of diagonal labels.

For self-dual legs the parity convention is $A^t=\epsilon A g_a(t^2)$, with $\epsilon^2=1$. There is no order-two hypothesis on $t$. The symmetry sign of the rectangle pairing is the product $\epsilon\zeta$ of the leg parities. `ClassicalLabels.Compatible` requires the signed multiplicity factors, after multiplication by their leg parities and plane signs, to agree in a common sign. It gives exactly the sign identity in `Polarized`. For a diagonal label and for a rectangle formed by two mutually conjugate-dual legs of equal degree, the invariant form is symmetric. In these two cases the required multiplicity signs have product one.
