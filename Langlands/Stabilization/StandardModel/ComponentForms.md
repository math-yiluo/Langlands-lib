# Component forms on the symmetric adelic Hecke module

Arthur, *The Endoscopic Classification of Representations*, §4.2, p. 174,
(4.2.4)–(4.2.5), gives the operator and endoscopic products. Corollary
4.2.1 on p. 175 compares the operator value at a normalizer lift with the
endoscopic value translated by $s_\psi$. In Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, §5.2, pp. 106–108,
see (5.2.3), the transfer following (5.2.8), (5.2.10) and Remark 5.2.2.
The calculation here works at component level, separating one finite
place $v$ from the complementary variables.

## The component data

Use `ψ : ParameterImage L P` and the quotient `ψ.Components` by the
identity component and fixed centre. A determinant presentation implies
`ψ.FiniteAbelian` by `ComponentSignsStatement`. The data `X : ComponentForms
ψ D σ p` use this property, a matrix realization of the barred centralizer,
an adjoint basis with the local root numbers, and a finite place $v$
above the index `p` where the Hecke datum `D` satisfies `Splits` for the
symmetries `σ`. There are four linear factors indexed by this component
group, two on the local slice space and two on the complementary one.

`X.terms hs ha` is a `ComponentTerms` on the actual module `D.symmetric σ`.
Here `hs` is `FinitePlaceProductStatement` and `ha` is `AdjointSignStatement`.
Its distinguished element is the component of the image of $-1$ in the
Arthur factor. Its elliptic set is the set of components containing a
geometrically elliptic element in the barred group. The sign on the
component of $g$ is characterized by `X.roots.value g`, the product of
multiplicity determinants for the selected adjoint factors.

## Products and comparison

For every component $x$, `X.op hs x` and `X.endo hs x` are the unique
linear forms with the following values on products.

$$
\begin{aligned}
f_G(\psi,x)&=\operatorname{opHere}(x)(f_v)\operatorname{opAway}(x)(f^v),\\
f'_G(\psi,x)&=\operatorname{endoHere}(x)(f_v)\operatorname{endoAway}(x)(f^v).
\end{aligned}
$$

`ComponentFormsStatement` gives these two evaluations, the geometric
and sign readouts, and `ComponentTerms.Generic` when `ψ.Generic` holds.
These statements do not require a local intertwining identity. In the
last implication, equality of the two local factors and equality of the
two complementary factors, with the endoscopic argument translated by
$s_\psi$, imply equality of the global forms on every symmetric test.
This implication uses the comparisons as explicit hypotheses. At a degree
where local classification is still being proved, the product formulas
remain available without assuming that comparison at the distinguished
place.

The factors themselves are inputs. Identifying them with local weighted
traces, transfers and products at the remaining places, showing independence
of normalizer and semisimple lifts, and proving the local comparisons are
separate mathematical assertions. This gives the linear extension step
and its generic specialization only.
