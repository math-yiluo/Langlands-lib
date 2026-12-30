# Translation by one endoscopic character

Fix a marked matrix datum with a projection to the absolute Galois group coming from a Weil map system. The elliptic torus and its resolution are held fixed as the endoscopic character $\chi$ varies. These constructions combine the arithmetic character map of `AbsoluteClass` with the matrix translation of `TranslatedDatum` for the comparison of Labesse IV with Kottwitz–Shelstad §7.1.

`absoluteCharacter` embeds the character group in continuous degree one of the dual of $[T_{\rm sc}\to V]$ at the chosen arithmetic level. A `CharacterLift` records a representative and full torus lifts. `liftCharacter` makes a choice for every character by quotient surjectivity and `FullLift.ofCycle`. For every such choice `fixed` and `fixed_kappaBar` identify the restriction of the multiplier on the twisting matrix to the fixed covering torus. It is the **inverse** of the geometric point determined by $\chi$, because the lift uses the inverse of the total cocycle vertex. The level already splits the fixed subtorus by `EndoscopicTorus.splitsAt_fixed`.

Labesse §IV.3, pp. 516–518, gives the geometric character and the comparison of pairs. To compare conventions with Kottwitz–Shelstad §7.1, p. 106, let $i:V\hookrightarrow T$ be the image inclusion and $r:T_{\rm sc}\to T$ the covering map onto the derived torus. Kottwitz–Shelstad take $\eta(w)=t_w\eta_1(w)$ and project $(t^{-1},s)$. For the same direction of change, with Weil multiplier $u$ and twisting multiplier $d$, our cycle has coordinates $(i^*u,(r^*d)^{-1})$. These are the inverses of the projected relative coordinates $(i^*(u^{-1}),r^*d)$ in that convention. The source uses a crossed homomorphism $t$. `FullLift` chooses $u$ pointwise and only its projection is required to be a continuous cocycle.

In particular, `translatedCocycle` is `matrixFactor` times the original cocycle, where `matrixFactor` embeds $c=$ `M.factor`. In the ambient complex `multiplier_class` gives
$$
[(c,1)]=\operatorname{ambientClass}(\operatorname{absoluteCharacter}(\chi))^{-1}.
$$
Indeed `FullLift.ambientClass_eq` identifies the product of the restricted cycle and $(c,1)$ with a boundary at $d^{-1}$. This explains why `central_iff` tests for triviality of the ambient restriction and `compare_iff` tests for equality of restrictions.

For two translations with continuous sections and a common prescribed global cocycle class, `equivalence_iff` identifies equality of the characters with the existence of a matrix equivalence centralizing the marking pointwise. This specializes the comparison of data and pairs in Kottwitz–Shelstad §§2.1 and 7.2 to one marking. It assumes reductivity of the translated target. The proof applies `translatedDatum_equivalence_iff` and injectivity of the arithmetic character map. The comparison uses the same level on both sides.

When the initial dual group is the marked torus and the cocharacter inclusion for $V\to T$ has an integral Weil-equivariant retraction, `toralSection` obtains a section from the resulting crossed lift. `datum` gives an `EndoscopicDatum` with its translated central cocycle. `datumAtBase` gives one at the original prescribed cocycle if the ambient class is trivial. These constructions assume the reference marking and do not assert ellipticity of the translated datum.
