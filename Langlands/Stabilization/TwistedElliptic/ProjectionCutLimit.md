# Trace product and transport limits with independent outside cuts

`TraceDensity.Cut` packages a fixed compact identity neighborhood in an
adelic group. Its `part` on a subgroup consists of those points outside a
finite set $s$ that belong to this neighborhood. Its `boxes` multiply this
part by the chosen one-place sets at $s$, and `mass` is the real value of
their measure.

The module uses these definitions to compare measures with independently
chosen cuts. Compact separation by coordinates (`eventually_away_mem_nhds`)
shows that any two cuts coincide on the outside subgroup for all sufficiently
large $s$. Thus the outside mass in `BoxMeasures.UnitLimit` tends to one for
every cut. For two trace products with the same local parameter volumes,
`Cut.trace_limits` applies the product formula for boxes and the one-place
trace ratios. At fixed $s$ the limiting ratio is the product of the local
ratios times an outside mass ratio $c_s$ tending to one.
`Cut.connected_limits` obtains these trace products from the connected trace
product statement, equivalent geometric character modules and uniqueness of
the measure with the given covolume.

For `IsTransport.cut_limits`, restrict an existing outside identification to
larger finite sets. Its geometric formula restricts as well, and
`OutsideEquiv.eventually_image` shows that it eventually sends the prescribed
source cut to the prescribed target cut. The hypothesis giving the limit for
every test now gives the desired transport limit for these boxes.

Finally `tendsto_cut_cancel` combines the comparisons. Suppose $n/d$ and
$n'/d'$ tend to nonzero values $a$ and $b$ with the finite set fixed, while
$d'/j$ tends to $c_s a/b$ and $d=wj$ eventually. The product of the second
ratio divided by the first with the third equals $wn'/n$ eventually, so its
limit is $c_s$. The proof uses `Filter.curry` for the iterated limit, first
letting the local radius decrease to zero and then enlarging the finite set.
