# Restriction to an elliptic torus: the reduction

The theorem `endoscopicRestriction_of_inputs` proves `EndoscopicRestrictionStatement` (module `EndoscopicRestriction`) from eight propositions of the Library:

- `PreCharacterStatement` (global Tate–Nakayama: vanishing of $H^2$ of adelic classes of an anisotropic torus, and functoriality of the Tate–Nakayama image);
- `GeometricCharacterStatement` (the Tate–Nakayama isomorphism for an anisotropic torus);
- `SpecialBracketStatement` (the inner-form abelianization of a special point);
- `ConnectedEnlargementStatement` and `SpecialMeasureStatement` (the auxiliary data of a `SpecialData`);
- `AlignedResolutionStatement`, `SpecialTorusStatement` and `PreFactorStatement` (module `AlignedResolution`: Labesse IV.3 and II.4.4).

It also uses the theorem `adelicCoefficient`, which proves `AdelicCoefficientStatement`. The proof follows Labesse, *Stable twisted trace formula: elliptic terms* (2004), §IV.3, p. 518, and Lemma II.4.4, pp. 495–496. This file proves no new result about the inputs themselves.

## Auxiliary lemmas

The namespace `Adelic` adds functoriality lemmas for adelic classes and wide points: `classMap_extend`, `map_square`, `classMap_proj_map`, `wideMap_comp_apply`, `onPoints_comp_apply`, `diagonal_onPoints`, `wideMap_action` and `liftedConjugation_map`. `iso_inv_square'` reads a commutative square of isomorphisms backwards in any category.

`TorusResolution.InnerAb` is the cochain condition `EndoscopicTorus.HasInnerAb` written for a torus resolution of an arbitrary subgroup of $G^*$. `innerAb_iff_hasInnerAb` shows that for a stable model it is the condition `TorusResolution.HasInnerAb` of `SpecialBracket`. `TorusResolution.ambientMap` is the map of ambient complexes $[T_{\rm sc}\to T]$ given by maps of the two tori. `InnerAb.map` transports the condition along maps of the covers $G_{\rm sc}$, of the tori and of $T_{\rm sc}$ over $G^*$: the class $z$ goes to its image under `ambientMap`.

## The torus part

Fix `a : T.Alignment X`.

- `continuous_toSpecial`. The topology on `T.R.ClassH0` is the finest group topology for which the edge map `classEdge` from the adelic points of $V$ is continuous. `toSpecial_classEdge` shows `toSpecial ∘ classEdge = classEdge ∘ (map of adelic points along a.quotient)`. So the group topology induced by `toSpecial` is one of these, and `toSpecial` is continuous. No hypothesis is needed.
- `surjective_toSpecial`. The theorem assumes `AdelicCoefficientStatement` and vanishing of $H^2$ (`CoeffComplex.VanishesTwo`) for the adelic classes of $S_{\rm sc}$. Take a cycle $z=(c_1,c_2,c_3)$ of the complex of $X$. Vanishing of $H^2$ writes $c_1$ as the coboundary of some $u$. `AdelicCoefficientStatement` makes the boundary $w$ of $(u,1)$ a cycle, and its class is trivial. The cycle $z/w$ has trivial component in degree $-2$. Moving its other two components back along `a.sc` and `a.quotient` gives a cycle of the complex of $T^\theta$ that `inclusion` sends to $z/w$. So the class of $z$ lies in the image.
- `compatible`. The theorem assumes `SpecialBracketStatement`. It gives a function $b$ such that `X.R.HasInnerAb D g t` holds exactly when $t=b(g)$. Transporting `X.R.InnerAb D g (b g)` along the inverse isomorphisms of the alignment gives a toral value for every $g$. `toSpecial_ambientToClasses` identifies `toSpecial` on ambient classes with `ambientMap` along the alignment. For two values $z$ and $t$ from the same $g$, transporting $z$ gives a value for `X.R`, so it equals $b(g)=t$.

## The lift

For `toSpecial_fromFixed`, let `g : Ssc → Usc` satisfy `g ≫ T.j = X.R.f ≫ a.sc.inv`. Take $c\in H^1(\mathbb A_F/F,S_{\rm sc})$, the continuous cohomology of $\Gamma_F$ with coefficients in $S_{\rm sc}(\bar F\otimes_F\mathbb A_F)/S_{\rm sc}(\bar F)$. Then `toSpecial` kills the image of $g_*c$ under `T.fromFixed`. Its middle cocycle is the boundary of the cocycle of $c$, placed in degree $-2$. The proof checks this componentwise.

`lift_of_factor` assumes `GeometricCharacterStatement`, `PreCharacterStatement`, an anisotropic $S_{\rm sc}$, such a `g`, and the factorization property of `PreFactorStatement` for `g`. Let $\nu\in X_*(S_{\rm sc})$. By Tate–Nakayama it has a class in $H^1$ with that Tate–Nakayama image. Functoriality carries this class along `g` to $U_{\rm sc}$. The descent identity `A.D.induces` evaluates $\kappa$ at $g_*\nu$ as the torus character at `fromFixed` of the class. By the restriction hypothesis that is $\chi$ of `toSpecial` of it, which is $\chi(1)=1$. So $\kappa$ is trivial on $g_*X_*(S_{\rm sc})$. The factorization gives `j : Ssc → P.A` with `j ≫ P.i = g`. Then `j ≫ P.i ≫ T.j = X.R.f ≫ a.sc.inv`, which is the `Lift`.

## Assembly

In `endoscopicRestriction_of_inputs`, for an elliptic torus containing the point, `AlignedResolutionStatement` gives a model `M`, a resolution `R` and a `ResolutionAlignment`. `ConnectedEnlargementStatement` gives an enlargement, and `SpecialMeasureStatement` gives a normalized measure. Together they make a `SpecialData` at the same point, with an `Alignment` built from the `ResolutionAlignment`. For a given alignment, `SpecialTorusStatement` gives anisotropy of $S_{\rm sc}$, so `PreCharacterStatement` gives the vanishing of $H^2$ for surjectivity. Continuity and compatibility are the theorems above. For the lift, `SpecialTorusStatement` gives `g`, `PreFactorStatement` gives the factorization, and `lift_of_factor` concludes.
