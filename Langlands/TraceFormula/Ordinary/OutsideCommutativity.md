# Commutativity of the level algebra outside a finite set

For an adelic family of compact open levels $L$ and a finite set of finite places $V$, `OutsideAlgebra.SphericalOff L V` asks for commutativity of each complex level algebra at a place outside $V$. It is preserved when $V$ grows. `commutative` deduces commutativity of the algebra for the full outside level `L.away V`. For a connected reductive group `exists_sphericalOff` provides some finite exceptional set for every such family. The proof gives no particular bound on that set.

## Reduction to finitely many local algebras

The product decomposition `split` separates a place $p$ outside $V$ by projecting to $G(F_p)$ and multiplying by the inverse of the inserted local component. The map preserves products, as can be checked one component at a time. `mem_level` expresses membership in `L.away V` by all the local level conditions outside $V$, using `AdelicLevels.away_eq`. Thus `split_level` carries the level to the product of the local level with the level outside $V\cup\{p\}$.

The argument uses `LevelHecke.productTensorHomOfEquiv_doubleCoset` to express a double coset under this splitting as the image of a pure tensor. Two such tensors commute whenever their corresponding factors commute. Take a pair of outside group elements. By `AdelicLevels.eventual`, both belong to the local levels off a finite set of places. Induct on that set. A place already in $V$ can be dropped, and at any other place split off the local commutative algebra and apply the induction hypothesis to the remaining components. For the empty set the cosets are units. Finally `span_doubleCoset` extends the result by linearity in each variable.

## Existence of a finite exceptional set

`uniform` proves uniform integrality of the levels. Project the compact outside subgroup for the empty set of finite places to the finite adeles. Its local images contain the prescribed levels by insertion at one place. The result follows from `AdelicGroupPoints.isUniformlyIntegral_of_le_finiteLocalImage`.

The point groups over finite completions are totally disconnected by affine point evaluation. `Hecke.integralFamilyCornerCommutativity` applies to the uniformly integral family with its eventual membership property. At each place outside the resulting finite set, the injective multiplicative comparison `LevelCorner.toCorner` transfers commutativity of the convolution corner back to the level algebra. These arguments derive the outside hypothesis of `UnitaryClass.exists_heckeLabel` from the local conditions.
