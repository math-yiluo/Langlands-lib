# Existence of transported Haar measures

`adelicTransportExists` proves `AdelicTransportExistsStatement` of
[AdelicTransportSteps](AdelicTransportSteps.md). For an adelic pair and
a prescribed Haar measure on $A(\mathbb A)$, it gives a family of Haar
measures on the stabilizers satisfying `TransportsFrom`.

First use `AdelicPair.exists_sliceComparison` from
[AdelicTransportModel](AdelicTransportModel.md). At each place a
descended smooth subgroup supplies trace charts comparing a stabilizer
with the ordinary image of $A$. Calibrating against the same reference
measure and cancelling it gives simultaneous comparisons between every
pair of stabilizers.

Then `AdelicPair.transportsFrom_of_slices` of
[AdelicTransportGlobal](AdelicTransportGlobal.md) uses these local
measures to normalize global Haar measures. At the identity the
pushforward to $H(\mathbb A)$ equals the pushforward of the prescribed
measure along the inclusion of $A$. With no exceptional places, the
normalization ensures that translation of the coset by $g$ transports
the pushed measure by $h\mapsto g^{-1}hg$. Taking $g$ in the stabilizer
and composing with left translation gives right invariance.

For two stabilizers agreeing away from a place, take just that place
as exceptional. The common outside mass of any compact identity
neighborhood cancels in the ratio of tube volumes, leaving the required
local comparison for every closed matrix representation.
