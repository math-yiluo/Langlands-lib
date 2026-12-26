# Reading signs from the multiplicity matrices

The theorem `planeBlocks` proves `PlaneBlocksStatement.{u, v, i}` from
the module `Langlands.Stabilization.StandardModel.PlaneBlocks`. Given
block data `M : PlaneBlocks D ψ`, it returns finiteness of `ψ.scalars`,
the determinant map `M.determinants : Determinants D ψ`, the rotations
`M.rotations : Rotations M.determinants`, and the two block formulas.
All auxiliary declarations are private to the namespace
`ParameterImage.PlaneBlocks`. Let $\varepsilon(b)$ be the private `sign`
of a bit $b$: $\varepsilon(0)=1$ and $\varepsilon(1)=-1$.

## Determinant signs

The field `M.matrices` describes the joint range of the blocks. Every
group element therefore has some sign vector $a$ and torus element $z$
with `M.block i g = multiplicityMatrix D z a i` for all $i$ (`form`), and
every pair $(z, a)$ is realized by some element (`realize`). Computing
the two-by-two determinants gives $\varepsilon(a_i)$ on both lines and
planes (`det_matrix`). The private `bits g` chooses one such $a$, and
`bits_spec` states $\det(\texttt{M.block}\ i\ g)=\varepsilon(\texttt{bits}\ g)_i$.
This is the first block formula of the statement.

Since $\varepsilon$ is injective, the bits are determined by the
determinants. Multiplicativity of the determinant and
$\varepsilon(a+b)=\varepsilon(a)\varepsilon(b)$ in $\mathbf Z/2$ make
`bits` a homomorphism `signs` into `Multiplicative D.raw`, and any
representation of `g` by a pair $(z,a)$ gives `signs g = a`
(`read_signs`). Realizing each sign vector with all torus coordinates
equal to one proves surjectivity (`onto`).

## Rotations

For a torus element $z$, `turn z` is a chosen element realizing $z$ with
all bits zero. The blocks of such elements are diagonal and multiply
coordinatewise (`rotations_mul`). Since the embedding is injective, this
gives the group law of `turn`. Its block values are
`multiplicityMatrix D z 0 i` (`turn_spec`), the second block formula. The
upper left entries on planes recover the torus coordinates, so `turn` is
injective (`turn_inj`). Continuity follows by checking the matrix entries
through the embedding (`turn_cont`). These elements have trivial
determinant signs, and an element with trivial signs is represented with
$a=0$, so it equals `turn z` for its torus coordinates; thus the range of
`turn` is the kernel of `signs` (`turn_image`).

For `turn_action`, write `g` with bits $a$ and torus element $w$ and
compare blocks of `g * turn z` and `turn z' * g`, where $z'$ inverts the
coordinates of $z$ exactly on the planes with $a_i = 1$. On a plane with
$a_i=0$ both sides are diagonal and commute. On a plane with $a_i=1$,
multiplying the antidiagonal block of `g` by a diagonal block on the
right equals multiplying by the inverse diagonal block on the left. On
lines the rotation block is the identity.

## The identity component

The range of the continuous homomorphism `turn` is preconnected and
contains one, so it lies in the identity component. Conversely the
continuous determinant of each block maps the identity component into a
preconnected subset of the finite set $\{1,-1\}$. Such a subset is a
singleton, and the value at the identity is one. Hence the kernel of
`signs` equals `Subgroup.connectedComponentOfOne ψ.centralizer`
(`kernel`). This argument needs no inverse to the torus map.

## The fixed centre and the scalar relation

`minusMatrix` has determinant minus one on lines and one on planes. Every
index is good with multiplicity one or two (`M.shape`), so this is
$\varepsilon(D.z_i)$ (`scalar_sign`). By `M.minus`, an element with value
$-1$ has blocks `minusMatrix`, so its bit vector is `D.z`
(`scalar_bits`). If `D.z` lies in `D.raw`, realize it with every torus
coordinate equal to minus one. The resulting blocks are `minusMatrix`,
so `M.minus` identifies the element with the ambient negative identity.
The negative identity commutes with all lifts and hence belongs to the
fixed centre (`scalar_exists`).

The field `fixed` of `Determinants` follows from `M.fixed`: an element of
the fixed centre with value one is the identity, whose signs are
trivial; otherwise its value is minus one. Finiteness of `ψ.scalars`
(`scalar_finite`) follows from the injective map to `Bool` that records
whether the value is one, because by `M.fixed` every element has value
one or minus one.
