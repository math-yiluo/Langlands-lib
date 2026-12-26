# Opposite blocks, ordinary induction and the two Asai signs

`UnitaryPairsStatement` identifies the two ordered blocks for the unitary series. The formulas implement Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, p. 140, (5.8.3), the matrix action preceding (5.8.4), (5.8.4) and (5.8.6), in the first step of Lemma 5.8.1, pp. 141–142, (5.8.9). The Asai convention is that of §2.2, p. 13, unnumbered Asai decomposition and trace formulas following the proof of Lemma 2.2.1, where the two traces of the pure interchange are the dimension and its negative.

Let $H$ have index two in $\Gamma$, and fix $t\notin H$. In (5.8.3) these are $L_{\psi/E}$, $L_\psi$ and the chosen lift of conjugation. A `Block` consists of the two GL coordinates $g,u$ of a homomorphism with the factors exchanged outside $H$. Both coordinates are one at the identity. For $x\in H$ they multiply componentwise in $xy$, while outside $H$ one has $g(xy)=g(x)u(y)$ and $u(xy)=u(x)g(y)$. `first` is $g|_H$.

Take blocks $a,b$ with finite basis sets $I,J$. For $\delta^2=1$, the first coordinate of `act` on $(X,Y)\in M_{I,J}(\mathbb C)\oplus M_{J,I}(\mathbb C)$ is

$$
 Z_x=g_a(x)\begin{cases}X&x\in H,\\\delta Y^t&x\notin H\end{cases}u_b(x)^t.
$$

Exchange $a,b$ and $X,Y$ for the second coordinate. The transpose is ordinary complex-linear transpose. `Induces` supplies the subgroup representation

$$
 \rho(h)X=g_a(h)X g_b(tht^{-1})^t
$$

and a linear equivalence from the pair space to its induction, sending $(X,Y)$ to $x\mapsto Z_x g_b(t)^t$. It intertwines `act` with right translation. This uses `Representation.coindV`, the space of functions with $f(hx)=\rho(h)f(x)$. Support modulo $H$ is automatically finite. Thus this is precisely the induction model in (5.8.4), including the conjugation on the second argument.

For a single block, `Diagonal` identifies the first coordinate at $(X,X)$ after the same change $X\mapsto Xg_a(t)^t$ with `ClassicalReflection.Unitary.asai` on `first a`. The formula holds for every scalar $\delta$. For the two signs this is the Asai action. On $H$ it uses $\rho$ with $b=a$, and outside $H$ it sends $W$ to

$$
 g_a(xt^{-1})(\delta W^t)g_a(tx)^t.
$$

Finally, on the pair for $a=b$ and $\delta=1$, the equivalence with coordinates $(X+Y)g_a(t)^t$ and $(X-Y)g_a(t)^t$ intertwines the action with Asai plus and Asai minus in this order. Together with `Induces` this gives (5.8.6). No splitting of the extension, condition $t^2=1$, or irreducibility hypothesis is needed. The statement starts with the two GL coordinates and does not construct the global parameter.
