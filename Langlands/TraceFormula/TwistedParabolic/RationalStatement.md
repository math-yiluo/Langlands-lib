# Ordered classification of rational parabolic subsets

`Langlands.TraceFormula.TwistedParabolic.RationalStatement` formalizes Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4449–4461 and 4495–4559. Compare Müller–Wakatsuki, `muller-wakatsuki-2607-18870-v3`, PDF SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §2 pp. 3–5 in the standard case.

Let G be connected reductive over a number field. Choose a maximal split torus and generic cocharacter, and assume that the adjoint automorphism θ of the chosen rational base point δ₀ preserves the resulting minimal parabolic and Levi. The statement first identifies the algebraic adjoint automorphism at every point on rational sections. For every standard P it asks for the equivalence between nonemptiness of the rational normalizer and θ-stability, with normalizer P(F)δ₀ in that case.

For each based action as in `BasedStatement`, stability of the parabolic indexed by J is equivalent to invariance of J and hence to J being the union of a unique set of simple-root orbits. Two order isomorphisms express the classification. The first sends an orbit index to the actual standard parabolic of its union. The second sends a stable standard parabolic to its normalizer. In particular inclusion is reflected even when the parabolic subsets are compared only as sets of rational points.

The order formulation combines the source correspondence with rational standard parabolic classification and the order on standard parabolics. The finite orbit index of `Cutoff` is used without any assumption on the order of θ on the split center. No integration or choice of Haar measures occurs.
