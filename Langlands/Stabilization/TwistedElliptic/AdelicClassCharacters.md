# Rational classes in an adelic class

Let \(x\) be a rational section of a connected reductive group \(G\) over
a number field \(F\). Suppose \(i:I\to G\) represents its centralizer
and \(I\) is connected reductive. Write \(B_x\) for the rational conjugacy
classes in the geometric class of \(x\) that are adelically conjugate to
\(x\). The multiplicity in question is the size of \(B_x\).

`adelicClassesEquivRelativeSha` gives a bijection
\[
 B_x \simeq \ker\bigl(\mathrm{ShaOne}(I)\longrightarrow
                          \mathrm{ShaOne}(G)\bigr).
\]
This follows by composing the [centralizer cocycle classification](../../Shimura/PEL/HarrisKottwitzAdelicConjugateClasses.md)
with the inverse of [the relative comparison](ShaRelative.md). The kernel
is the fibre over the neutral class in pointed sets.

Put \(A_I=\mathrm{DualCentreSha}(I)\). Assume `HasShaOrder` for \(I\),
the equality of the orders of \(\mathrm{ShaOne}(I)\) and \(A_I\).
Then `adelicClasses_bound` proves finiteness and
\[
 |B_x|\le |A_I|,\qquad
 |B_x|=|A_I|\ \Longleftrightarrow\
 i_*c=1\text{ for every }c\in\mathrm{ShaOne}(I).
\]
Indeed \(A_I\) is finite and contains zero, so the order equality gives
finiteness on the centralizer side. Equality in the bound amounts to
surjectivity of the inclusion of the fibre.

If \(G\) satisfies the Hasse principle, `adelicClassesEquivHasse` drops
the automatic condition on the ambient class. The class of \(x\) goes to
the trivial Hasse class because a conjugator from \(x\) to itself lifts
to \(I\), making the centralizer cocycle a coboundary. In this setting
`adelicClasses_card_iff` identifies the exact count with `HasShaOrder` for
\(I\). Given that equality, `adelicClassesEquivCharacters` uses a
[choice of pointed bijection](CocenterOrder.md) to label \(B_x\) by
complex characters of \(A_I\), with \(x\) labelled by the trivial
character. This construction asserts no canonical pairing.

For a torus centralizer `adelicClassesEquivTorusCharacters` uses
[torus duality](TorusOrder.md) directly. A simply connected derived group
and cyclic image of the Galois action on \(\pi_1(G)\) suffice for the
ambient Hasse principle by `hasse_subsingleton` and `kerOneFacts`.
Thus `adelicClasses_card_torus_of_cyclic` gives the exact torus count
under these two ambient conditions.
