# Localization of the companion summands

The additional term in Arthur, *The Endoscopic Classification of
Representations*, §5.2, pp. 265–268, (5.2.12), uses the difference of
two traces. The involution calculation of §5.4, p. 293, (5.4.11), gives
the normalization

$$
\tfrac18\operatorname{tr}((1-R)I(f))=
\tfrac14\operatorname{tr}(I(f)|_{\ker(R+1)}).
$$

See also Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, §6.2, p. 163, (6.2.10), and §6.4, pp. 184–185,
(6.4.21)–(6.4.22). `FamilyCompanion.expansion` uses weight $1/4$ per
occurrence on the negative space. `FamilyCompanionTensorStatement` is a
derived result about these occurrences for the outside unit construction
in Arthur, §3.5, p. 161, preceding (3.5.9). The trace identity itself is
treated in `CompanionTrace`.

Fix an ordinary expansion on the families of a Hecke system and a
companion action at one coordinate. Assume the coordinate group is
connected reductive and locally of finite type, its test subgroup for the
central character is trivial and the induced action preserves the inner
product. Take the given Hilbert sum decomposition of the negative space.
The statement uses the outside Haar and uniform spherical action results,
with the discrete tensor criterion and its spherical tensor, pure tensor
and discrete copy inputs.

There exist companion models and a finite enlargement of the coordinate's
exceptional set, both chosen before localization. The models have the
prescribed compression traces. `OnSummands` requires that each action
preserve the inner product and that a linear isometric equivalence to the
specified summand intertwine the actions.

For any component forms and component used to define the enlarged side,
take a localization of its positive expansion. `ordinary` retains every
place, datum and local row, restricting the active labels and localization
map to the ordinary indices of the disjoint sum. Assume the following.

* The ordinary restriction satisfies `SphericalSupport`.
* If the companion coordinate is among the localized data, the places
  contain the enlargement and the outside levels there agree with the
  spectral ones. Every companion summand with a nonzero vector fixed by
  those outside units is active.

Then the enlarged localization satisfies `SphericalSupport`, including
scalar spherical action on all active labels and the inclusion of every
occurrence with outside fixed vectors over the localized data. This works
also when the companion coordinate occurs on the ordinary side. For any
compact coordinates satisfying `LocalProducts`, including the volume
calibration and local unitary occurrence hypotheses, there is a tensor
model with those same coordinates.
