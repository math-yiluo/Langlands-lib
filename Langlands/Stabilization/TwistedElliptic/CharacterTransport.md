# Recovering a marked datum by character translation

Fix matrix pairings $P,Q$ for two elliptic endoscopic data in the same ambient matrix model, a splitting level $K$ for the reference torus of $Q$, local Weil maps $i_j$, and a normal section $N$ for $Q$. The projection of $Q$ is the absolute Weil projection. Write $D$ for the global datum of $P$ and $D_\chi$ for `Q.characterDatum` formed using $N$ and a character satisfying the local tests at $K$.

`P.RecoversAt` asks for one matrix $x$ that gives a global equivalence from $D$ to $D_\chi$ and aligns the two markings along the specified geometric torus isomorphism $e$. In particular
$$
 x P.\mathrm{mark}(e^*z)x^{-1}=Q.\mathrm{mark}(z)
$$
for every dual torus point $z$. This is an internal comparison of the character transport of Labesse (2004), IV.3, pp. 517–518, with matrix equivalence in the setting of Kottwitz–Shelstad (1999), §§2.1 and 7.1–7.2.

## Criterion at a fixed transport

Assume both ambient marking conditions, agreement of the ambient embedding with the full reference marking, and equality of projections. For any transport $C$ of the pre-endoscopic class groups over $e$, `recoversAt_iff` proves
$$
 P.\mathrm{RecoversAt}(e,\chi)\quad\Longleftrightarrow\quad
 \mathrm{markedClass}_{P,Q}(e,C)=Q.\mathrm{absoluteCharacter}_K(\chi).
$$

The lifted character represents the right hand class. The realization criterion for `markedClass` therefore reduces the equality to the existence of a realization for that lift. From a matrix equivalence the proof compares the two ambient cocycles using the inverse equivalence, then constructs the realization with the section attached to $N$. In reverse, the marked class has trivial ambient image. This gives the required cocycle comparison and turns the realizing matrix into a global equivalence for the same section.

`local_of_markedClass` also uses triviality of the ambient image. Pulling the resulting coboundary back along each $i_j$ proves the local tests for any character representing the marked class. Injectivity of `absoluteCharacter` gives `recoversAt_unique` for the fixed alignment. At the identity alignment of $Q$ with itself, the identity matrix matches the sections and the marked class is trivial, so `recoversAt_refl_iff` singles out $\chi=1$.

## Arithmetic tests

For each $C$, `ratio` pulls the source character back along $C^{-1}$ and the target resolution map and divides by the target character. `arithmeticTests_iff_recoversAt` applies `arithmeticTests_iff_ratioClass` at the absolute level above $K$. The tests hold exactly when **every** transport admits a locally admissible character equal to this ratio and recovering $D$ at the specified alignment. The local membership follows from the class equality in the forward direction. In reverse the criterion gives that equality by substituting the prescribed ratio.
