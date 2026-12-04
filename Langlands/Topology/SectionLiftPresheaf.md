# Germs of lifts of a prescribed section

Let \(T\) be a topological space, \(R\) a commutative ring,
\(f : A \to B\) a morphism of presheaves of \(R\)-modules on \(T\) and
\(s \in B(T)\) a global section.

## Declarations

- `sectionLiftPresheaf f s` is the presheaf of sets on \(T\) whose value on
  an open \(U\) is the set of \(a \in A(U)\) with \(f(a) = s|_U\). Restriction
  is that of \(A\); it preserves this condition by naturality of \(f\).
- `sectionLiftFiberEquiv f s x` identifies the stalk of this presheaf at
  \(x\) with the set of \(a \in A_x\) such that \(f_x(a)\) is the germ of
  \(s\) at \(x\).
- `sectionLiftFiberEquiv_germ`: under this identification, the germ of a
  local lift is the germ of its underlying section of \(A\).

## Proof

The map from the stalk of lifts to \(A_x\) takes underlying germs. It uses
that the forgetful functor from modules to sets preserves the filtered colimit
that defines a stalk. A germ of a lift lies over the germ of \(s\) because
the lift maps to a restriction of \(s\).

The map is injective because forgetting the lift condition is injective on
each open, and the stalk functor on presheaves of sets preserves this
injectivity. For surjectivity, let \(a \in A_x\) be represented on an open
\(U\) with \(f_x(a)\) equal to the germ of \(s\). The two sections of \(B\)
then agree on a smaller neighbourhood \(W\) of \(x\). The restriction of the
representative to \(W\) is a lift of \(s|_W\), and its germ is \(a\).
