# Coefficient comparison for each parameter component

The theorem `sigmaApplication` proves `SigmaApplicationStatement.{u, v}`
from the module `Langlands.Stabilization.StandardModel.SigmaApplication`.
Given the comparison theorem `h : SigmaStatement`, a matrix parameter image
$\psi$, any barred presentation $B$ of its centralizer $S_\psi$ modulo the
fixed dual centre, and an element $y$ of the parameter component group
$\mathcal S_\psi$, it shows for the component $x$ of the barred group $K$
corresponding to $y$:

1. the chosen Weyl coefficient equals the chosen elliptic coefficient,
   $i_\psi(x) = e_\psi(x)$ (`B.iPsi h.1 x` and `B.ePsi h.1 h.constants x`);
2. every Weyl enumeration `D : WeylFibre B.group (B.component x)` gives the
   elliptic value `B.ePsi h.1 h.constants x`;
3. every elliptic transversal `R` of the same component gives the Weyl value
   `B.iPsi h.1 x`.

This is the comparison of the spectral and endoscopic coefficients on a
single component in Arthur, *The Endoscopic Classification of
Representations*, §4.5 pp. 199–200, following (4.5.2)–(4.5.3), and in Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, §5.7 p. 130.

## Proof

The proof is a direct application of the third law in `SigmaLaws`, namely
`SigmaComponent`, for the constants `h.constants`. The law is extracted as
`h.constants_spec.2.2.1`. Besides this law, the proof uses only the
enumerations `h.1`, which define the chosen sums, and the constants
`h.constants` that already occur in the statement.

Let $x$ be `ψ.barredEquiv B y`. By definition `B.component x` is
`Component B.group g` for the chosen representative
$g =$ `(Quotient.out x).val`, and `(Quotient.out x).property` shows
$g \in K$. The group $K$ is reductive by `B.reductive`. Hence
`SigmaComponent` applies to $K$ and $g$. For every Weyl enumeration $D$ of
this component and every elliptic transversal $R$ of it, it gives

$$
  \texttt{iWeight}\ D = \texttt{eWeight}\ (\texttt{h.constants})\ K\ R .
$$

The proof records this as the local statement `compare`. The three
conclusions are its instances:

1. With $D =$ `B.weyl h.1 x` and $R =$ `B.ellReps h.1 x`, whose
   transversal property is `B.ellReps_spec h.1 x`, both sides are by
   definition the chosen coefficients. The coercion of the rational
   `B.iPsi h.1 x` to ℝ is `iWeight (B.weyl h.1 x)`, and
   `B.ePsi h.1 h.constants x` is `eWeight h.constants B.group (B.ellReps h.1 x)`.
   These identifications hold definitionally.
2. Fixing $R =$ `B.ellReps h.1 x` and letting $D$ vary gives the claim for
   all Weyl enumerations.
3. Fixing $D =$ `B.weyl h.1 x`, letting $R$ vary and reversing the equality
   gives the claim for all elliptic transversals.

Both kinds of representatives are therefore universally quantified, as in
the statement. The proof uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.
