# Finite support for the commuting-pair comparison

`CommutingPair.reps` constructs a finite transversal under $G^0$ in each
component for the elements $s$ with finite $Z(C_G(s))$. This is the
support bound for the first coordinate when summing the elliptic terms
in either order in Arthur's Lemma 8.3, §8, p. 59.

Full centralizers and their centers transport under conjugation. If there
is any relevant element $s$ in the component, take a maximal torus $T$
in the connected centralizer. Every relevant element has finite order,
so `ComponentSlice.overlap` conjugates it into $sT$. Apply the power and
weight pattern argument `ComponentTransversal.finite_of_center` to full
centralizers. Each contains $T$ at points of $sT$ and centralizes its
corresponding point. The relevant points on $sT$ are therefore finite.
Their orbits contain all relevant elements. Take a representative in the
component from each of these finitely many classes. If there are no
relevant elements the orbit set is empty.
