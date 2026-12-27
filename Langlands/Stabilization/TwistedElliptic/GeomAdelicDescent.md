# Descent of fixed geometric adelic points

Let $F$ be a number field, $D=\mathbb A_F$ and $B=\bar F\otimes_F D$.
Write $\pi:\operatorname{Spec} B\to\operatorname{Spec} D$ for scalar
extension. The map `sigmaSpec` is induced by $\sigma\otimes 1$ for
$\sigma\in\operatorname{Gal}(\bar F/F)$ and satisfies
$\pi\circ\operatorname{sigmaSpec}(\sigma)=\pi$.

For every $F$-scheme $Q$, `exists_adelicPoint_of_fixed` shows that a
$B$-point $d$ fixed under precomposition by all these maps comes from a
$D$-point. This is the descent step of the
[adelic comparison](AdelicComparisonReduction.md). Allowing arbitrary
$Q$ makes the result applicable to a homogeneous space without assuming
that it is affine.

## Testing the descent condition

Two $F$-embeddings of $\bar F$ in a field differ by an $F$-automorphism
of $\bar F$, by normality (`closure_conjugate`). Given two maps to a
local $F$-algebra $R$, apply this result in its residue field. After
adjusting one map by the resulting automorphism, the images of each
$x\in\bar F$ are congruent roots of its minimal polynomial. Separability
makes the derivative at $x$ nonzero, so its image in $R$ is a unit.
Uniqueness of such a root in its residue class gives equality in $R$
(`closure_conjugate_local`). This uses only uniqueness of lifts.

Thus two maps $B\to R$ agreeing on $D$ differ by precomposition with
$\sigma\otimes 1$, by the tensor product property. In scheme language
`scalarExtension_local` compares two maps from $\operatorname{Spec} R$
over the same map to $\operatorname{Spec} D$. Their composites with
$d$ agree by the fixed point hypothesis.

## From local tests to descent

`hom_ext_local` detects equality of morphisms $f,g:X\to Y$ by precomposing
with all maps from spectra of local rings. Apply the test to the canonical
map from the spectrum of each stalk of $X$. The closed point gives
$f(x)=g(x)$. On sections over any open of $Y$, restriction to the spectrum
of a stalk at a point of the inverse image computes the germ
(`appLE_stalk`). Equality on all germs gives equality on sections by the
sheaf property.

Consequently any two maps into $\operatorname{Spec} B$ with equal
composites under $\pi$ have equal composites under $d$. The map $D\to B$
is faithfully flat by base change of $F\to\bar F$ and symmetry of the
tensor product. Faithfully flat descent for affine sources and targets
of the cover gives `scalarExtension_effectiveEpi`. The lemma `over_desc`
uses the effective epimorphism to descend the compatible morphism and
cancels the cover to check its structure map to the base.
