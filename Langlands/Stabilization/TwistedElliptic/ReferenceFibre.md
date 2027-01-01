# The fibre over the original matrix datum

Let $D$ be the globalization of the original matrix datum $U$ with the given local Weil maps. Fix an ambient marking, a splitting level, and a normal section. Let $D_\chi$ denote the resulting translated datum for a locally admissible character $\chi$. Write $S$ for the image of the marked dual torus, $T$ for the full ambient torus, and $H=U.\mathrm{dual}$.

* `referenceFibre` is the set $F$ of such characters for which $D$ and $D_\chi$ are globally equivalent.
* `referenceCosets` consists of the cosets $xT$ for global equivalences $x$ from some $D_\chi$ to $D$ that normalize $S$.

These constructions compare the character transport of Labesse (2004), IV.3, pp. 517–518, and the matrix equivalence of endoscopic data in the setting of Kottwitz–Shelstad (1999), §§2.1 and 7.1–7.2. The following count is derived for this family.

## Identifying the target

`reference_equivalence` obtains a matrix $t$ from `recoversAt_refl_iff` at the trivial character. It sends $D$ to $D_1$ and centralizes $S$ pointwise, so $t\in T$ by the ambient marking condition. Composing with this equivalence identifies $F$ with the fibre at $1$. By the normalizer criterion at $1$, the equivalence can be chosen to preserve $S$ setwise. The alignment criterion then gives `mem_referenceFibre_iff`, which expresses membership as recovery at some geometric isomorphism of the marking.

Every transporter $x$ in the count normalizes $T$, since it normalizes $S$ in the ambient dual group. Thus $txT=xT$ and $txt^{-1}T=xT$. Using $t$ in one direction and $t^{-1}$ in the other proves `referenceCosets_eq` and `reference_stabilizer`. The first identifies the transporter cosets with those at $1$, and the second identifies the automorphism cosets of $U$ with the stabilizer cosets at $1$.

## Count

`referenceCosetsEquiv` combines `characterFibreEquiv` at $1$ with `autCosetsEquiv` for the original $U$. It yields a bijection
$$
 F\times U.\mathrm{Out}\times N_H(S)/S \simeq \mathrm{referenceCosets}.
$$
`card_referenceCosets` gives the product of the three orders. If the arithmetic tests for the original pairing against itself hold at the absolute level, `card_referenceCosets_of_tests` gives
$$
 |\mathrm{referenceCosets}|=|F|\, A.\mathrm{outerIndex}\, |N_H(S)/S|.
$$
The last step applies `outerIndex_of_tests` with `endoscopicTransport` and `preCharacter`. The formula concerns the realized ambient cosets. Its proof does not require all ambient Weyl elements to occur.
