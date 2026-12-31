# The arithmetic unitary data over the fourth cyclotomic field

`pairExpansionUnitaryArithmetic` proves `PairExpansionUnitaryArithmeticStatement`.
It takes $E$ to be the fourth cyclotomic field of $\mathbb Q$.
Irreducibility of the fourth cyclotomic polynomial gives degree
$\varphi(4)=2$. The square of its distinguished primitive fourth root $i$
is a primitive second root, hence equals $-1$. Fix an embedding $j$ of this
field into $K=\overline{\mathbb Q}$.

Choose an embedding $\phi:K\to\mathbb C$. Normality and separability provide
an automorphism $\sigma$ over $\mathbb Q$ with
$\phi\sigma=\overline{\phi}$ by comparison of the two complex embeddings.
In particular $\sigma^2=1$. For any root of unity $x$ in $K$, the complex
number $\phi(x)$ has norm one, so injectivity gives $\sigma(x)x=1$.
Algebraic closedness supplies $a$ with $a^4=-1$, to which this argument
applies since $a^8=1$.

Every absolute Galois automorphism $\tau$ restricts via $j$ to an
automorphism of the normal extension $E/\mathbb Q$. By quadraticity,
it acts either as the identity or as the unique nontrivial conjugation $c$.
The norm identity for $j(i)$ implies that $\sigma$ does not fix $j(i)$,
and gives $c(i)=-i$. Therefore $\varepsilon(\tau)$ defined by
$\tau(j(i))\ne j(i)$ detects precisely the second case. It is locally
constant because it is constant on right multiplication by the fixing
subgroup of the finite extension $\mathbb Q(j(i))$.

Finally the proof uses $P$ and $iJ$ as Gram matrices over $E$. It checks
that each squares to the identity and is fixed by the conjugate transpose,
using $c(i)=-i$ for the second matrix. Both matrices thus represent their
own inverses. Entrywise evaluation under $j$ gives the specified matrices
with scalar $j(i)$ over $K$.
