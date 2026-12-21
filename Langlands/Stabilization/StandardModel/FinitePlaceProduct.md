# Products at one finite place

Arthur, *The Endoscopic Classification of Representations*, §4.2,
p. 174, (4.2.4) and (4.2.5), defines the operator and endoscopic forms
by their values on products. The following algebraic result explains the
passage from such values at one finite place to a linear form on the full
space of symmetric adelic tests. It is derived from the Hecke module and
its slice spaces.

Fix `D : HeckeData F G`, a family of local symmetries `σ`, and a finite
place $v$. Write $H$ for `D.symmetric σ`. Let $H_v$ and $H^v$ be the
spans of the two sorts of slices of $H$ in `PlaceTests`, obtained by
fixing the complementary coordinate and the local coordinate respectively.
Assume `D.Splits σ (.inr v)`, meaning that every product of elements of
these two spaces belongs to $H$.

`FinitePlaceProductStatement` asserts that the products span $H$ over
$\mathbf C$. Moreover for any linear forms $l$ on $H_v$ and $r$ on
$H^v$ there is a unique complex linear form $A$ on $H$ satisfying

$$ A(f_v f^v)=l(f_v)r(f^v). $$

The hypothesis concerns closure under multiplication of slices. The
spanning conclusion uses the finite level in the Hecke bound and compact
support modulo the central subgroup. The result allows that subgroup to
have noncompact local projection. It makes no assertion about separating
one archimedean variable, about continuity of distributions, or about
which local factors occur for a particular parameter.
