# How to check a square

All indices on the board start at zero. '#' means prisoner. For n ≥ 2,
the optimizer [square.cpp](../scripts/square.cpp) prints an attaining
board and, optionally, a text certificate. The separate C++17 program
[check_certificate.cpp](../scripts/check_certificate.cpp) accepts a file
and optionally an expected side and population. It has no link dependency
on the optimizer. See [the paper](../paper/exact-squares.pdf), pp. 4–5,
for the mathematical obligations and [the results](../data/square-results.json)
for the hashes and witnesses. A hash identifies an exact file; it is not an
optimality test.

## Text format

Read whitespace-separated decimal integers in this order:

1. Side n, proposed optimum S; n row masks in top-to-bottom order, bit j
   the cell in column j from the left.
2. For k = 1 through ceil(n/2): k and a root offset, then n levels.
   A level is a count m followed by m groups of four unsigned 32-bit
   integers. Node IDs are 1 through m in order; the root is 1.
   At the terminal depth there is just node 1, value 0, not serialized.
3. An arc is indexed by x = a + 2b, where a and b are the two bits in
   this column. Zero means forbidden. Otherwise the low 24 bits are the
   next node and the high byte is a signed two's-complement adjustment.
   The arc indexed by 0 must exist with zero adjustment at each node.

Read a pair of rows left to right. Add the root offset to all arc
adjustments along its path; an undefined path has value minus infinity.
The resulting function is U_k. The verifier first tests the physical
witness by counting actual neighbours, not by relying on row tests.

## Why the upper tests suffice

U_k(a,b) bounds the number of prisoners strictly above row k with
rows k and k+1 fixed to a,b, when rows 1 through k have passed all
tests (here row numbers start at 1). The top condition is U_1 ≥ 0
on every admissible pair. Each legal triple (a,b,c) must satisfy

    U_{k+1}(b,c) ≥ U_k(a,b) + pop(a).

This proves the majorant property by induction even if a layer is not
tight. The checker synchronizes both paths and stores the largest
accumulated difference for each depth, pair of nodes and window state.
Checking each new column needs only the sum of the previous triple and
the number of additional occupied cells the previous centre allows.
Whenever a prefix survives, appending all zeros works on the source path
and cannot invalidate the row test. Therefore a missing destination or
positive difference at a prefix is already enough to reject. Zero-weight
zero arcs are checked explicitly. Every cache hit compares the full key.

Read another layer in the reverse row order for the lower half. The
seam must satisfy, for every b,c and h = ceil(n/2),

    U_h(b,c) + U_{n-h}(c,b) + pop(b) + pop(c) ≤ S.

The checker bounds each suffix independently by maximizing its remaining
arc weights plus its first-row population. The optimizer tries three
separate bounds: twice the arc weights plus r times the first population
and (2-r) times the second for r = 0,1,2. Each choice sums to twice the
correct score on a matching pair of paths. This only prunes suffixes
that cannot improve the incumbent.

## Recorded scope

The release has been checked independently at n = 14,15,16,17,18.
We also changed the root offset of the n = 15 top layer from 0 to 1;
the next Bellman check rejected the file. The n = 19 check was stopped
after layer 6 for cost. The 19–21 results therefore rely on the exact
solver and separate direct checks of the witnesses; do not label them
independently checked upper certificates or Lean evaluations.

The optional release archive `square-certificates.zip` (SHA-256
`e3f24143fa9c3b82e83a25972d23835a7ca6606e3a8f9b95b3c37379864f6d5d`)
contains the LF-normalized certificates p14.txt through p21.txt.
The solver can regenerate the files without downloading anything.
A different correct attaining witness can pass the mathematical test
without matching the reference digest.
