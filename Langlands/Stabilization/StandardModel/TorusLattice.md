# The lattice behind the torus calculation

This proves the lattice facts used in the torus case of Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8,
pp. 57–58, in the proof of Theorem 8.1. Here $M$ is an integral
endomorphism of the character lattice $L=\mathbf Z^d$. Its application
in the comparison is $M=w-1$.

Evaluation identifies points of $(\mathbf C^\times)^d$ with additive
maps from $L$ to the additive presentation of $\mathbf C^\times$.
This follows by evaluating on the standard basis and expanding every
lattice vector in that basis. The kernel on torus points consists of
the maps factoring through $L/ML$.

For $\det M\ne0$, the determinant formula for the index of a sublattice
gives $|L/ML|=|\det M|$. Finite abelian group duality over the complex
numbers gives the same cardinality for the characters of this quotient.
To prove surjectivity on torus points, take coordinatewise roots of
order $\det M$, allowing negative powers, and precompose evaluation with
the adjugate matrix. For $\det M=0$, a nonzero integral vector in the
left kernel gives a one-parameter subgroup annihilating $ML$.
