# Global elliptic data and the global class of the cocycle

Kottwitz and Shelstad, *Foundations of twisted endoscopy* (1999), §2.1, pp. 17–18, prescribe a class of central cocycles modulo everywhere locally trivial classes in the global case. Condition (2.1.4a) allows a cocycle that is cohomologous to the prescribed representative at each place. In contrast the fixed-class formulation, as in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.1.5, pp. 8–9, takes the actual cohomology class as input. The latter section works over a local field.

`MatrixClasses.decomposition` relates these two conventions for a `TwistedMatrixLGroup` and an arbitrary family of continuous localization maps. The result uses `GlobalEndoscopicDatum` from `Endoscopy.Data.Localization` and its equivalence from `LocalizationOut`. Each summand uses `EndoscopicDatum L b` from `Endoscopy.Data.Basic`, with its own ellipticity and equivalence predicates.

Given a continuous central cocycle $a$, take `IsSystem` representatives $b$ of all globally distinct classes restricting to the class of $a$ at each place. `exists_system` produces such a set by taking representatives of a quotient. Then there is a bijection

$$\coprod_b \{D:\mathrm{EndoscopicDatum}(L,b)\mid D\text{ elliptic}\}/{\sim}
\;\simeq\; \{D:\mathrm{GlobalEndoscopicDatum}(L,a,f)\mid D\text{ elliptic}\}/{\sim}.$$

Here $f$ denotes the family of localization maps. The bijection preserves the subgroup, twisting element and actual cocycle on representatives. It makes no assumption on the size of the localization kernel.

## Proof

The main point is `cohomologous`. Suppose $x$ carries the first subgroup to the second and $x\tilde s_1 x^{-1}=z\tilde s_2$ for $z$ in the dual centre. For a Weil element $w$, choose a lift $(y,w)$ in the second subgroup by its splitting. Apply the two commutator identities to $(x^{-1}yx,w)$ and $(y,w)$ respectively. Cancellation gives

$$a_1(w)=a_2(w)\,z\,y z^{-1}y^{-1}.$$

Conjugation on the centre is independent of the lift, since two lifts of $w$ differ by an element of the dual group. Thus this is a single global coboundary identity. The proof also verifies symmetry and transitivity of the coboundary relation in matrix coordinates.

`globalize` uses the actual cocycle and restricts the global coboundary to each place. `equivalent_iff` shows that the fixed-class equivalence is precisely the pullback of global equivalence. Thus `collect` descends to quotients. The global coboundary calculation and uniqueness in the representative system force equal classes to have the same index $b$. This proves injectivity. Conversely a global datum has an actual cocycle satisfying the local conditions, so it determines an index $b$ and a proof of the required global cohomology relation. Replacing that proof leaves all the matrices unchanged and gives surjectivity.
