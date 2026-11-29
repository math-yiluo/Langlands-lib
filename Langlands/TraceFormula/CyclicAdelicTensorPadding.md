# Padding the level of an adelic tensor

When a finite level is enlarged, keep the previously selected local tests and insert
the local integral indicator at each new place. `CyclicAdelicTensorPaddingStatement`
asserts equality of the resulting full adelic tests for every archimedean factor.

On an adelic matrix integral outside the old level, every new factor is one. If the
matrix fails an integral condition outside the old level, either the new away factor
still vanishes or the new explicit local indicator at the offending place vanishes.
This proves `finiteSchwartzTest_padFiniteTensor`, and multiplying by the archimedean
factor gives `globalizationTest_padFiniteTensor`.

For the upper field, use the full preimages of the two base levels. The grouped
upper factor at an old base place is unchanged. At a newly added base place, the
product of the upper indicators is the indicator of the Weil integral subgroup by
`mem_integralSubgroup_localIntegers_iff`.
