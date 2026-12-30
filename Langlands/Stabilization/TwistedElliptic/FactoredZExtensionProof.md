# Factoring a central isogeny through a z-extension

`HasseFinite.zExtensionFactorization` proves the
[factorization statement](FactoredZExtension.md) over any field. The proof
uses the central torus in the source of the given z-extension. The torus can
have a positive-dimensional kernel in the target, so the construction first
passes to its image.

## The two factors

Write $p:H\to G$ for the z-extension and $c:C\hookrightarrow H$ and
$d:D\hookrightarrow G$ for the derived subgroups. The definition of a
z-extension gives the first subgroup with $C$ simply connected. The second
exists by `derivedSubgroupRepresentability`. Since $p$ is surjective with
central kernel, [the induced map on derived groups](../../GroupScheme/CentralSurjection/DerivedMap.md)
$g:C\to D$ is a central isogeny and $dg=pc$.

By `reductiveCentralTorusSurjectivity` there is a central torus
$i:R\hookrightarrow H$ such that multiplication $R\times C\to H$ is surjective.
In `central_torus_image` we factor $pi$ as $jq$ through its
[schematic image](../../GroupScheme/Torus/ImageProof.md), a torus $B$.
The projection $q:R\to B$ is flat and surjective, using geometric integrality
of $R$. Centrality passes through the flat surjection $p$ and descends along
$q$, so $j:B\hookrightarrow G$ is central.

The homomorphism $u:B\times D\to G$ with factors $j,d$ is surjective since
its composite with $q\times g$ is the surjective map from $R\times C$ through
$H$. Because $D$ is semisimple its centre is finite. The [kernel projection
lemma](../../GroupScheme/Reductive/CommutingMultiplicationKernelProjection.md)
therefore gives finiteness of the kernel of $u$. The commuting multiplication
criterion shows that $u$ is a central isogeny. This is
`image_product_isCentralIsogeny`.

## Lifting after multiplication

By [the isogeny section theorem](../../GroupScheme/Torus/SurjectionIsogenySectionProof.md)
there are a positive integer $n$ and $s:B\to R$ with $qs=[n]_B$.
In `torus_power_isCentralIsogeny` we check that $[n]_B$ is itself a central
isogeny. Its scheme-theoretic kernel is closed in $B$ and killed by $n$.
Since $B$ is of multiplicative type, the [bounded exponent criterion](../../GroupScheme/Torus/BoundedExponentSubgroup.md)
gives finiteness of the kernel even when the characteristic divides $n$.
Multiplication is flat and surjective on the torus, so finiteness of the
morphism follows by descent from its kernel. Centrality follows from
commutativity.

Take $A=B\times C$ and $m=u\circ([n]_B\times g)$. The product of the two
isogenies is a central isogeny. For the composite, `lift_product` uses the
[composition criterion](../../GroupScheme/Reductive/ReductiveSimpleFactorDecompositionReduction.md)
for a source generated pointwise by its centre and derived subgroup. It applies
because $B$ is commutative and $C$ is perfect. The homomorphism $r:A\to H$
is multiplication of $is$ and $c$. On all test schemes we have

$$
 p(r(b,x))=j(q(s(b)))\,d(g(x))=j([n]_B b)\,d(g(x))=m(b,x).
$$

Finally `exists_factored_zExtension` applies [existence of z-extensions](../../GroupScheme/ZExtensionExistenceProof.md)
to a connected reductive number field group and uses this factorization.
