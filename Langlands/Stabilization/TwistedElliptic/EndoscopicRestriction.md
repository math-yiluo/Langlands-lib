# The character restriction for a special point

Labesse, *Stable twisted trace formula: elliptic terms* (2004), §IV.3, p. 518, uses a surjection on relative cohomology to view a character attached to a special point as a character attached to a torus. Lemma II.4.4, pp. 495–496, gives the torus factorization which relates this character to the pre-endoscopic complex.

## The two maps

Write $q$ for the special point, $I_q$ for its stable centralizer, $T$ for an admissible elliptic torus containing its chart coordinate, and $V=T/T^\theta$. In the small complexes of `TorusResolution` the comparison takes the form
$$
 [1\to T_{\rm sc}\to V]\longrightarrow
 [S_{\rm sc}\to T_{\rm sc}\to V]\longrightarrow
 [T_{\bar\kappa}\to T_{\rm sc}\to V].
$$
Here $S_{\rm sc}$ is a maximal torus in the simply connected cover of the derived group of $I_q^\circ$. The left complex is for the fixed subgroup $T^\theta$. The right one is the pre-endoscopic complex of `PreTorus`.

`EndoscopicTorus.Alignment` identifies the two choices of ambient cover, $T$, $T_{\rm sc}$ and $V$ for the left and middle complexes, with the maps to the group and the quotient maps respected. `inclusion` applies the resulting maps to adelic classes, with trivial component on the leftmost term. `toSpecial` passes to total degree zero. `Lift` specifies a map $S_{\rm sc}\to T_{\bar\kappa}$ over $T_{\rm sc}$. Given this lift, `projection` uses the inverse identifications on the two common terms, and `toEndoscopic` passes to cohomology. `Lift.factor` proves that the composite is `toPre` by computing all three components on a cocycle. The two inverse maps on adelic classes cancel, and the degree $-2$ map is trivial.

## Existence and characters

`EndoscopicRestrictionStatement` is the comparison needed for elliptic special points. Given the containing elliptic torus, it asks for a choice of auxiliary data at the same point allowing an alignment. For any such alignment it asks for continuity and surjectivity of `toSpecial` and compatibility with ambient abelianization. `EndoscopicTorus.HasInnerAb` uses the cochain condition of `SpecialBracket` with the torus resolution. `Compatible` requires existence of these toral ambient values and equality in the middle complex for any two values coming from the same adelic group element. Finally, when the torus character is the restriction of a character for $q$, the statement asks for a `Lift` for its pre-endoscopic torus.

`restrict_exists` pulls back a continuous character along the continuous map `toSpecial`, and `restrict_injective` uses surjectivity to recover the original character uniquely. The proof of `matches_iff` uses compatibility and `SpecialBracketStatement` to compare both restrictions to $G(\mathbb A_F)$, giving the same condition $[\kappa^*]=\omega$. `EllipticEndoscopy.factor_character` lifts an arbitrary class through the surjection and applies `Lift.factor` and the descended character identity. Consequently the character on the middle group is obtained from the descended character by `toEndoscopic` whenever the stated lift and surjectivity are available.
