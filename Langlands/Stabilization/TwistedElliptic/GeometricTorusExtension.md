# Extending across the product of two tori

`TorusResolution.extend_of_point_kernel` takes maps $l:T\to U$ and $r:Z\to U$
of tori over a field of characteristic zero. Assume that every geometric point
of $U$ is $l(x)r(y)$. A geometric homomorphism $f:T\to V$ satisfying
$f(x)=1$ whenever $l(x)r(y)=1$ extends to a geometric homomorphism $U\to V$
whose composite with $r$ is trivial.

The proof applies `Langlands.Endoscopy.Rigid.exists_hom_factor_of_points`
over the algebraic closure with the two homomorphisms $f$ and the trivial map.
The auxiliary equivalence `coord` converts affine points over that field to
`Geom`. Its naturality for homomorphisms and for base changes converts the
surjectivity and kernel conditions to the two hypotheses above. The two
conclusions then follow by forgetting the commutative group scheme structure.
