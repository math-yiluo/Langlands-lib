# A finite group of coordinates independent of the splitting field

Write $A\xrightarrow{f}B\to C$ for the three tori over $F$, $X_T$ for
the geometric cocharacter lattice of $T$, and $\Gamma$ for the absolute
Galois group of $F$. The construction needed for the first two terms is

$$
Q=(X_B)_\Gamma/\operatorname{im}(X_A\xrightarrow{f_*} (X_B)_\Gamma),
\qquad Q_{\mathrm{tors}}\subset Q.
$$

These are `Target` and `Bound`. The geometric lattice $X_B$ is finitely
generated since $B$ splits over the algebraic closure. Finite generation
passes to both quotients. Thus `finite_bound` follows from the finiteness
of the torsion subgroup of a finitely generated abelian group.

At a finite Galois splitting level $E/F$, `value` evaluates the tensor of
idèle classes with the cocharacters of a torus in the geometric adelic
class group. `value_inj` and `value_act` express injectivity and
compatibility with restriction of Galois automorphisms. The map `post`
is postcomposition on cocharacters. Tensoring `post` with the identity on
idèle classes gives `push`. Its compatibility with evaluation follows on
pure tensors from `classMap_ideleValue` after choosing idèle representatives.

The map `coord` extends a cocharacter of $B_E$ to the algebraic closure
and projects to $Q$. It kills $f_*$ and is Galois invariant. If $Nx=f_*s$,
then $[E:F]\operatorname{coord}(x)=0$ by summing the Galois translates,
so this coordinate belongs to the same finite group for every level.
Conversely, `coord_kernel` shows that a zero coordinate can be witnessed
at the given splitting level. Extension identifies the cocharacters of
both split tori with their geometric lattices. For $B$, inverse extension
followed by projection to finite-level coinvariants descends through the
geometric coinvariants by equivariance. Applying this map to an equality
with an element of the image of $X_A$ supplies a cocharacter $t$ of $A_E$
with $x-f_*t$ zero in the finite-level coinvariants. This is the condition
used by `KernelTensor.compare`.
