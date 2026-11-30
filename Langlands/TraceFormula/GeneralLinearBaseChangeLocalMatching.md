# Local norm pairs and their orbital integrals

`adelicNormPairLocalData_of_rational` uses
`GeneralLinearWeilAdelicLocalizationStatement` to express the
coordinate of the Weil twist as the entrywise local Galois action.
Applying the local coefficient map to the global norm equation gives
the norm association at each place, with the image of the same
rational conjugating matrix. The separability of the rational ordinary
characteristic polynomial persists in each local field.

`AdelicNormPairLocalData.centralizerEquiv` identifies the twisted
centralizer with the ordinary centralizer by the local norm
centralizer construction. That construction requires a cyclic
coefficient algebra and a topological embedding for coefficient
extension. At each place `isCyclicAlgebra_localGalois` supplies the
cyclic structure of the local coefficient algebra with the local Galois
action, and `isEmbedding_localBaseChange` supplies the embedding. Both centralizers are commutative by
regular semisimplicity and this isomorphism.
`AdelicNormPairLocalData.orbitalIntegral_eq` uses the coordinate Haar
measures and the associated centralizer measures to apply local
concordance. It transports the equality back to the place-point
quotients. This implements the local matching convention of
Henniart–Lemaire, I.2.5. [Local matrix centralizers](../BaseChange/LocalNormCentralizer.md)
[Adelic localization](GeneralLinearWeilAdelicLocalizationStatement.md)
