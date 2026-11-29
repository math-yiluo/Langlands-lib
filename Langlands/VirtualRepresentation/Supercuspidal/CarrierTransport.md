# Changing carriers of supercuspidal lattices

Let `K` be a p-adic field with its canonical topology. The basis of its full
supercuspidal lattice consists of actual supercuspidal isomorphism classes
indexed by positive rank. `carrierBasisEquiv` applies the Library's
`supercuspidalClassCarrierEquiv` at each rank, keeping the field and rank
fixed. The class equivalence matches two representatives exactly when there
is an intertwining equivalence between them. It preserves unitarizability,
which gives the restriction `carrierUnitaryBasisEquiv`.
[Supercuspidal class carrier equivalence](../../Representation/Classification/SupercuspidalCarrierEquiv.md)

`carrierLatticeEquiv` and `carrierUnitaryLatticeEquiv` use
`VirtualRepresentation.reindex` to carry each finitely supported integer
coefficient to the corresponding class. The generator lemmas follow from
`Finsupp.domLCongr_single`. The theorem
`includeUnitary_carrierUnitaryLatticeEquiv` proves that inclusion of the unitary
lattice commutes with reindexing. On a single coefficient both routes place
the same integer at the same full basis class because the unitary basis
equivalence is the subtype restriction of the full one. Induction on finitely
supported functions extends the equality to the whole lattice.
[Integral lattices](../Integral.md)

Henniart (2000), §2.5, printed pp. 445–446, defines the free integral lattice
`R_A(F₀)` on the disjoint union over positive ranks `n` of the sets
`A⁰_{F₀}(n)`. By §1.1, printed p. 439, these sets consist of all classes of
smooth irreducible supercuspidal representations of `GL_n(F₀)`. Unitarity
enters the section through the local images `φ_A(Σ, Π)`, which are sums of
classes of unitary supercuspidal representations and generate the subgroup
`R_A(F, 0)`. In the Library, `Lattice K` is the free integral lattice on all
supercuspidal classes of positive rank, and `UnitaryLattice K` is the free
integral lattice on the unitarizable subset of that basis. Both carrier
reindexings are derived constructions for the Library's universe-parametrized
lattices.
The field universe and both carrier universes are independent. The retained
source is `henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
[Henniart (2000)](https://doi.org/10.1007/s002229900033)
