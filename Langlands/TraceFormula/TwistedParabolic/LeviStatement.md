# Rational twisted Levi decomposition

`Langlands.TraceFormula.TwistedParabolic.LeviStatement` uses the conventions of `Rational`. The source is Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4495–4533. Compare Müller–Wakatsuki, `muller-wakatsuki-2607-18870-v3`, PDF SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §2 p. 4, for the component case.

For a connected reductive group over a number field take a maximal split torus, a generic cocharacter, and a subset J of the simple relative roots. Write P, M and N for the associated standard parabolic, standard Levi and unipotent radical. The first three equalities identify the images of their groups of sections under `principal` with the rational images of the three standard closed immersions. This comparison follows the definitions of `AdelicGroupPoints.basePointEquiv` and `ArthurTruncation.parabolicRationalImage`. It relates two descriptions of the rational points inside G(𝔸). It makes no assertion about measures or convergence.

For a twisted space with a rational point δ₀ preserving the minimal pair assume that the rational normalizer P̃ of P is nonempty. The statement requires preservation of M and N by the automorphism of δ₀ and of N by the automorphism of every point of P̃. The simultaneous normalizer M̃ of P and M is required to equal M(F)δ₀. The right action gives a bijection

\[
  \widetilde M \times N(F) \longrightarrow \widetilde P,\qquad (d,n)\longmapsto d n.
\]

In left coordinates this sends `(mδ₀,n)` to `mθ(n)δ₀`. Uniqueness is the rational Levi decomposition together with invariance of N. Finally, inclusion of these standard parabolic subsets implies inclusion of their standard Levi subsets and reverse inclusion of the unipotent subgroup functors, as suggested by `GroupScheme.StandardParabolicOrderStatement`.
