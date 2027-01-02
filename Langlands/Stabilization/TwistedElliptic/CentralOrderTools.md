# Auxiliary connected orders and characters of quotients

These lemmas supply two steps in comparing orders along central torus extensions.

* `CentralSequence.exists_order` uses `connectedTamagawa` to choose an identity resolution. Both its ambient class group and the localization kernel are finite and nonempty, so the resulting order is positive.
* `CentralSequence.character_lift` descends a rational character trivial on a presented kernel. The kernel property gives triviality on the canonical kernel inclusion, and the map is quasi-compact by affineness, so fpqc descent applies.
* `CentralSequence.characterIndex_cocenter` applies this to the derived subgroup. Every rational character is trivial there, so restriction from the cocenter to the group is surjective. Precomposing the characters by a fixed map from a commutative group scheme therefore gives the same image and index.
