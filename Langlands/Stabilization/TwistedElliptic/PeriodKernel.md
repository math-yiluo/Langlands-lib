# Characters on the geometric kernel of the torus quotient

For an `EndoscopicTorus`, write $v:T\to V$ for the quotient map in its
torus resolution. `fixedPart` is the commutative group scheme $\ker v$,
with inclusion `fixedPartι`. This construction retains all components.
The kernel is affine because it is closed in the affine torus $T$.

`TorusClass.characterFormEquiv` uses the perfect lattice pairing of a split
torus over the algebraic closure to identify its characters with integral
forms on geometric cocharacters. `characterFormEquiv_comp` expresses
pullback of characters as precomposition with the map of cocharacters.

`EndoscopicTorus.geometricRestriction` takes the character corresponding
to an integral form and restricts it to the geometric kernel. The module
proves the following facts about this map.

* It is surjective by `characterLattice.precompose_surjective_of_closedSubgroup_splitTorus`,
  since the base change of the inclusion is a closed immersion into a
  split torus.
* Its kernel equals that of `integralClass`. In `fixedPartι_zero` the
  base change of the scheme kernel is identified with the kernel of the
  base-changed quotient. This quotient is faithfully flat by the fppf
  quotient hypothesis and quasi-compact by affineness. `FpqcHomDescent`
  therefore factors any character killing the kernel through the quotient.
  Conversely a pullback kills the kernel by composition. Translating this
  equivalence to integral forms gives precisely `integralClass_zero`.

These assertions concern geometric characters. They require no assumption
of ellipticity or of character extension to the ambient reductive group.
