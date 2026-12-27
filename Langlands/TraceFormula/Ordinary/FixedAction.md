# Localizing the action on outside fixed vectors

Arthur uses a central character and a height condition in *A stable trace
formula I*, §1, p. 14, and passes to local terms in §3, pp. 48–49. The
following construction explains how the local height-domain representation
arises from a global norm-one representation with the prescribed character.

Suppose the global height domain is closed, the global representation has
continuous orbits, and a linear isometry identifies a space with exactly the
vectors fixed by the outside level. `CentralDatum.Level.localPoint` embeds
local points of the height domain by using the identity away from the level's
places. Its image commutes with the outside level. Consequently the central
extension from `CentralAction` preserves the range of the isometry on these
points. Transport through the isometry gives `fixedAction`. Injectivity proves
linearity and the group law, and the isometric embedding transfers continuity
of orbits. If the global action preserves norms, the local one does too.

For a global norm-one element with central outside part, `localPoint_mul`
writes it as the product of that central part and the embedded local part.
Applying the extended action gives `fixedAction_localizes`, including the
central character factor. `SectionFamily.FixedModel.localAction` applies this
construction to the selected inducing sections, and `localizes` and
`localAction_norm` give the corresponding identities on the model space.
