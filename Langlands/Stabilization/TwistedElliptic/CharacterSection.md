# Translating by characters at a common splitting level

Fix a matrix pairing $P$, an ambient marking, and an identification of the projection with that of the absolute Weil group in a `WeilMapSystem`. Fix continuous homomorphisms $i_j$ into this Weil group for the local comparisons. Assume one `NormalSection` for $P$. In particular, `normalSectionOfToral` supplies one whenever the initial dual group equals the marking.

## The arithmetic lift

`characterLevel` chooses a finite Galois level $K$ splitting the full ambient torus above any prescribed level. For any such splitting $K$, the field of `absoluteLevel` contains $K$ by `le_absoluteLevel`. Base change along this inclusion preserves the splitting, and the absolute level already splits the simply connected torus and the image torus. Thus `weilLift_characterClass` of `BarExtension` applies to the cocycle of **any** `CharacterLift` at $K$. The definition `crossedLift` chooses the resulting continuous crossed homomorphism. This construction requires no Galois-equivariant retraction of the cocharacter inclusion.

`sectionOfCharacter` now translates the normal section using `sectionOfNormal`, with the given pointwise full lifts. If the translated neutral centralizer equals the marking, `section_iff` gives the converse existence statement by the equivalence of `NormalSection`.

## The global datum

The subgroup `localCharacters` consists of the characters for which the ambient class becomes trivial along every $i_j$. For each character in this subgroup, `characterDatum` chooses its representative and full lifts by `liftCharacter`, uses the section just constructed, and forms the global matrix datum by `globalDatum`. `CharacterLift.isElliptic` supplies ellipticity. For any two choices of the initial normal section, `characterDatum_marked_iff` specializes `CharacterLift.marked_iff`. Two outputs are equivalent by a matrix centralizing the marking exactly when the characters coincide. This tests equivalences fixing the marking pointwise. It gives no assertion of injectivity after forgetting that condition.

The construction is an internal consequence of `BarExtension`, `NormalSection` and `TranslationReductive` for the comparison of Labesse (2004), IV.3, pp. 517–518, with Kottwitz–Shelstad (1999), §§7.1–7.2. The character subgroup and its class map are taken at the specified level. Independence of that map from the level is a separate question.
