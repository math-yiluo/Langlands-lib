# Geometric actions inside the reference fibre

Fix an elliptic pair $A$, a matrix pairing $P$ with datum $U$, its ambient marking, a Weil projection agreeing with the chosen Weil system, a splitting level of the full torus, local maps and a normal section. Write $F_0$ for `referenceFibre`, the characters passing the local tests whose translates are equivalent to the original datum. Write $X$ for `referenceCosets`, the marked normalizer cosets of equivalences **to** the original datum from those translates.

`MatrixPairing.referenceActions` is the set of actions on the geometric torus points paired with matrices realizing equivalences **from** the original datum to these translates. `referenceActionsEquiv` sends an action to the coset of the inverse matrix. Equality of cosets detects equality of inverse actions by the ambient centralizer property. Every representing matrix normalizes the marking, so the paired action of its inverse gives surjectivity. In particular the action set is finite. The argument does not require it to be a subgroup.

On this set `mem_preAut_iff_matchesRoots` identifies membership in $A.\mathrm{preAut}$ with preserving the original root pairs. This follows by expressing realization as recovery at an alignment and using `CharacterRoots`. The following comparisons further assume `ArithmeticTests` for $P$ with itself at the absolute level.

* Every geometric self-transport gives a realized action. Thus `preAut_eq` cuts out the geometric subgroup by the root condition. At **any** realizing action, `matchesRoots_iff_mem_transportRatios` identifies the root condition with membership of the character in the geometric ratio set $R$. In particular `transportRatios_eq_iff` characterizes exhaustion of $F_0$ by $R$, after forgetting the local subtype.
* `extraCharacters` is the difference between the underlying character values of $F_0$ and $R$. By `mem_extraCharacters_iff` it consists precisely of characters admitting a realizing action that fails the root condition. Write $E$ for this difference. Injectivity of the subtype inclusion gives $|F_0|=|R|+|E|$.
* The fibre count of `ReferenceFibre`, the Weyl equivalence of `MarkedActions`, and the geometric outer index formula of `TransportOrbit` give $|X|=|F_0|\,|A.\mathrm{Aut}|$. The geometric orbit formula now gives

  $$|X|=|A.\mathrm{preAut}|+|E|\,|A.\mathrm{Aut}|.$$

  The lower bound is an equality exactly when every realized action preserves roots, by finiteness and the inclusion of the geometric subgroup into the action set.
* If $U.\mathrm{dual}$ equals the marked range, the toral recovery criterion gives exhaustion. Then `preAutCosetsEquiv` identifies $A.\mathrm{preAut}$ with $X$, and `card_referenceFibre_mul_aut_of_toral` gives $|F_0|\,|A.\mathrm{Aut}|=|A.\mathrm{preAut}|$.

These are internal counts in the marked comparison of Labesse §IV.3 with Kottwitz–Shelstad §§2.1 and 7.1–7.2. They do not assert that the arithmetic tests always hold or that every translated datum has the original root system.
