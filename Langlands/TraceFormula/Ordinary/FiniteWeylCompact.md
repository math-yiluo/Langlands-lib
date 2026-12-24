# Finite-place compacts compatible with the rational Weyl group

`localNormalizerPoint` sends a rational normalizer point to the normalizer of the base changed torus over a field extension. It comes from restriction of the constant point and the base change equivalence for functorial normalizers. At a finite completion `baseChangeMulEquiv_localNormalizerPoint` identifies its image with the local coordinate of the principal adelic point.

For a connected reductive group over a number field with maximal split torus and generic cocharacter, `exists_finiteWeylCompact` gives `IsWeylCompactAt` at every finite place. Thus a single maximal compact gives the minimal parabolic Iwasawa decomposition and contains a representative modulo the local minimal Levi for every rational normalizer point.

The construction follows the finite-place construction in `Global.FinitePlaceStandardLeviCompact`. Extend the base changed torus to a maximal split torus over the completion. Use `bruhatTitsAvailability` and `validAssignmentTorusRebasing` to take a special vertex in its apartment. The available Iwasawa theorem gives maximal compactness and the parabolic decomposition. The surjectivity theorem `special_parahoric_normalizer_surjective` gives representatives for this larger torus inside the special compact.

The empty-index standard Levi represents the centralizer of the initial split torus, and this centralizer commutes with base change. Apply `weyl_factor_of_extension` with the base changed Levi and the extended torus. Transport the resulting factorization to the actual completion points by `baseChangeMulEquiv_map` and the principal point identity above.
