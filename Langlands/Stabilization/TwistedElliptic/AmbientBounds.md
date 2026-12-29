# Uniform cohomology bounds at a finite splitting level

Let \(G\) be a finite group, \(A\) a \(G\)-module with a class
\(\alpha\in H^2(G,A)\) satisfying `Langlands.Tate.IsTateClass`, and
\(D\) a finite free integral lattice with \(G\)-action. Scalars in the
representation category are the integers lifted to the universe of \(G\).
The estimates below are elementary consequences of the two finite-group
Tate–Nakayama results in the Library. They are useful for tori because a
larger splitting field can increase the order of \(G\) while preserving
the lattice and the image of its action.

## Degree one

`h1_card` applies `Langlands.Endoscopy.LocalDuality.finiteTensor` with
`Langlands.Tate.freeTensorCup` and `Langlands.Tate.normZeroCocycle`. The
result gives finiteness and an additive isomorphism between the torsion
of \(D_G\) and \(H^1(G,A\otimes D)\), hence equality of their cardinalities.

`coinvariantsTransport` and `torsionTransport` give the change of acting
group used to keep this cardinality fixed. They generalize the construction
in `Langlands.Stabilization.Elliptic.GlobalTateNakayamaClass` to arbitrary
universes. Given a surjection \(r:H\to G\) and an additive equivalence
\(f:M\to N\) intertwining the action along \(r\), the map induced by \(f\)
on coinvariants is well defined because every element of \(G\) lifts to
\(H\). Its inverse is induced by \(f^{-1}\). The composites are checked on
representatives. Transport of the annihilating integer in both directions
identifies the torsion submodules.

## Degree two

`h2_card` proves that for each positive integer \(n\),
\[
  \#H^2(G,A\otimes D)[n] \le n^{\operatorname{rank}_{\mathbf Z} D}.
\]
Indeed, the quotient map from invariant vectors to degree-zero Tate
cohomology is surjective by `Langlands.Tate.zeroClass_surjective`.
Composing with cup product by \(\alpha\), bijective by `freeTensorCup`
in degree zero, and the comparison in degree two gives a surjection
\(D^G\to H^2(G,A\otimes D)\).

For any surjection \(M\to Q\) from a lattice, let \(P\) be the inverse
image of \(Q[n]\). The restriction to \(P\) induces a surjection
\(P/nP\to Q[n]\). The sublattice \(P\) is finite free over the integers,
so `AddSubgroup.index_range_nsmul` computes the order of \(P/nP\) as
\(n^{\operatorname{rank}P}\). Positivity of this order gives finiteness in
Lean. The rank inequalities for \(P\subseteq M=D^G\subseteq D\) finish
the estimate.

## A multiple of a left inverse

`exists_retraction` starts with an equivariant injection \(i:M\to N\)
into a finite free integral lattice. The injection identifies \(M\) with a
sublattice of \(N\), so \(M\) is also finite free. The Library lemma
`Langlands.GroupScheme.TorusSurjectionIsogenySection.exists_equivariant_retraction`
applies to the integral linear map associated to \(i\). It produces a positive
integer \(n\) and an equivariant linear map \(p:N\to M\) with
\(p(i(x))=n x\). We take its underlying additive map and express the scalar
action as repeated addition. Both the identity and equivariance persist upon
inflating the actions along a homomorphism into the chosen group \(G\).
