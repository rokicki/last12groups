# Lean proofs for classes 1 and 5

**Class 1 is complete.** [The final theorem](Last12/Class1.lean)
proves distinct powers of the second generator and infinitude of the
literal signed presentation on line 2882. Its axiom report contains
the standard three Lean axioms and five uses of `native_decide`.
These trust the Lean compiler to evaluate the plain, four, rim,
small-degree and large-degree checks. The input files are data.
No Python result is assumed.

**Class 5 is complete.** [The final theorem](Last12/Class5.lean)
proves infinitude on all four census lines and distinct natural powers
of the specified generators. In addition to the standard axioms, its
printed dependencies contain six uses of `native_decide`. These verify
the [basis](FiveCheck/Basis.lean), [neighborhoods](FiveCheck/Columns.lean),
[keys](FiveCheck/Keys.lean), [exclusions](FiveCheck/Directory.lean),
[budgets](FiveCheck/Budgets.lean) and [payments](FiveCheck/RimTest.lean).
Both formalizations check disk replacements by kernel reduction.
The written proofs are [class 1](../hard/proof/infinite1.md) and [class 5](../hard/proof/infinite5.md).

~~~sh
cd lean
lake build Last12.Class1 Last12.Class5
~~~

## From the exact relators to a triangle problem

[Signed words](Crown/Census.lean) give five groups as quotients
by the specified relators, free cancellation and congruence.
The types with two generators have only four signed letters.
[The maps](Crown/Maps.lean) cover lines 2882, 2895, 27490,
34884 and 34888. [Bridge](Crown/Bridge.lean) proves infinitude
and distinct natural powers of the witness once the relevant
`NoCharge` assertion is proved. The witness is the second generator
on all lines except 27490, where it is the third.

Write $G$ for the set of frames and $g i^a$ for the step at color $i$
by $a$ from $g$. The steps add in each color and satisfy the rows
$x^a y^b z^c=1$ of the given class.
[Letters](Crown/Data.lean) of a second alphabet are an edge
color and a frame. A letter of color $i$ goes from $i$ to its cyclic
successor. A positive triangular word is
$$
 (x,g),\quad (y,g y^b),\quad (z,g y^b z^c)
$$
with integer charge $a$. Include also the zero triangle with all
three frames equal and either rotation of that zero triangle.

Use [common expansions](Class21/Word.lean) by inserting these
words. Two paths with integer counters represent the same
[trail](Crown/Trail.lean) if they can be enlarged to one word
with equal counters after adding the inserted charges.
The [action](Crown/Action.lean) at $i$ goes from the base color
$x$ to $i$ on the zero triangle at the current frame, takes the step
and finishes the zero triangle at the new frame. At $x$ take the
empty path and just add the exponent to the counter. A row of the
presentation now inserts a single triangular word up to zero
triangles. The [permutation model](Crown/Perm.lean) adjoins
the order-three shift. Distinct counters at the empty word force
distinct powers.

If the counters fail to be distinct, [the construction](Crown/Surface.lean)
numbers the edges of a common expansion and partitions it into
triangles in two ways. Rotation puts all faces in the same color
order. The signed difference of the charges is nonzero. Every
binary edge coloring summing to zero on each triangle has a
potential at the vertices. This is the parity invariant from the
[class 12 Euler argument](Class12/Euler.lean).

## The two-power theorem

In the [cyclic presentations](Last12/Cyclic.lean) write $a,b,c$
for $x,y,z$. The first set of relators is `abbbCC bcccAA caaaBB`.
The second is `aabbbC bbcccA ccaaaB`. In either group, if $i$ and $j$
are different generator names and $r,s$ are integers, then
$$
  i^r j^s = 1 \quad\Longrightarrow\quad r=s=0.
$$

To see this, act on the three sheets using the cyclic rotations of
the steps. Suppose the actions of $i^r$ and $j^{-s}$ coincide.
Choose the sheet where $i$ plays the role of $x$. Separation in the
finite action, proved below, forces both frame steps to return to
the starting frame. The step for $j$ now makes a zero triangle
and leaves the counter unchanged. The step for $i$ increases the
counter by $r$. Consistency forces $r=0$. Exchanging $i$ and $j$ gives
$s=0$. The two instances are `Last12.Class1.two_powers` and
`Last12.Class5.two_powers`. They use the same finite checks as the
infinitude theorems.

## Separating powers

[Cycle](Crown/Cycle.lean) passes from a cyclic action to the
action on surjections by composition. This makes equality at one
frame imply equality as functions. [Affine](Crown/Affine.lean)
uses a first coordinate $k$ modulo $m$ and a second modulo $p$.
The step by $a$ at $i$ changes $k$ to $k'=k+a e_i$ and adds
$T_i(k')-T_i(k)$ to the second coordinate. For any two colors and
any nonzero common shift there must be some starting $k$ where the
two differences differ. This is checked directly along with the
relations and the injectivity of each stride.

| Class | $m$ | $p$ | Strides |
|---|---:|---:|---|
| 1 | 38 | 11 | 1, 7, 11 |
| 5 | 52 | 3 | 1, 9, 29 |

The [tables](Crown/Tables.lean) were found by accumulating the
constant coefficients of translation increments in the polynomial
models. For class 1 take $U=-t$ with $U^3=-1+3U+2U^2$, and for
class 5 take $U=t$ with $U^6=-1+U^2$. At $k$ use zero for $x$,
$U^k$ for $y$, and for $z$ use $U^k(1+U^7)$ and
$U^k(U^2+U^{11}+U^{20})$ respectively. Lean checks the tables
without assuming these origins. [Frames](Crown/Frames.lean)
also verifies an order-12 permutation table for class 1. Together
these force the periods 228 and 52 in the two diagram problems.

## What holds in a minimum diagram

[Minimize](Crown/Reduced.lean) among diagrams of nonzero charge.
For class 1 minimize the number of zero triangles, then area.
For class 5 minimize area, then the number of nonzero triangles.
[Cancellation](Crown/Cancel.lean) excludes equal labels across
an edge. [Euler's inequality](Crown/Faces.lean) gives
$\sum(6-d_v)\geq 6$. We will only need this weaker version.

Two parallel edges have the same frame. At either endpoint one
can pass from the first frame to the second by steps in that
color alone. The colors being different, separation gives equality.
[Binary duality](Crown/Parity.lean) finds a set of triangles
with those edges as its whole boundary. There is
[one edge on each side](Crown/Boundary.lean) by counting to
three. [Closing](Crown/Cut.lean) each part by equating
the edges gives two smaller diagrams. Binary colorings extend
to the other part by using the colors of the three kinds of edges.
[Minimality](Crown/Parallel.lean) would make both charges vanish.

The [rotations](Crown/Net.lean) give vertex lists of incoming
edges. Between incoming edges $i,v(i)$ the outgoing edge is
$q(i)=p(v(i))$ with $p,q$ the two triangle rotations. The [local
proof](Crown/Link.lean) verifies simplicity and the sum around
each vertex using these lists. [Degrees](Crown/Degree.lean)
are even and at least four. A nonzero vertex sum requires degree
at least 92 or 26 respectively. No edge has to be protected.

## Four-valent vertices and simultaneous flips

A [ray](Crown/Ray.lean) is an edge seen from one end. At its
origin use `spin` to go to the next ray and use `side` to cross
that ray to the next vertex in the same triangle. Its [cyclic
list](Crown/Fan.lean) uses every ray at that vertex exactly
once. The [two endpoints](Crown/Home.lean) determine a ray.
[Reading the list](Crown/Around.lean) gives the starting ray
back for the first time at the degree of the vertex.

At degree four the label two steps along is the present label
with the bitwise exclusive or of the vertex color applied.
[The calculation](Crown/Four.lean) works in both classes.
The two choices [D and E](Crown/Kind.lean) are consistent at
every spoke. [Select](Crown/Pick.lean) any collection of
nonadjacent D fours, changing each incident label to its opposite.

The new frame on a spoke is determined by one triangle through
the unchanged midpoint of the opposite edge. The other triangle
[agrees](Crown/Adjust.lean) by the equality of the signed
difference at the far end of that spoke. Two corner equations imply
the third by the row relation. For any function of the sign and
label the [change of the sum](Crown/Shift.lean) comes entirely
from the selected corners. A rotation by two there preserves both
the signs and the multiset of labels. Thus the [new diagram](Crown/Recolor.lean)
is again a minimum, with the very same vertex lists.

[Adjacent fours](Crown/Separate.lean) would both be D.
Flip just the first. A label at the second would change while
its opposite stayed fixed. Thus arbitrary choices of D fours
are now allowed. At an edge with neither end a four the two
[sets of possible labels](Crown/Options.lean) are disjoint.
Otherwise the two opposite corners, which are distinct, could
realize a cancellation. The same lemma `realize` works for
any number of prescriptions with distinct opposite corners.

## Replacing disks

For the final [tie breaks](Crown/Best.lean) maximize the
number of incoming edges at degree at most four, six and eight
in succession. At equal earlier counts this gives the desired
comparison of the exact numbers of vertices. We impose the last
two tie breaks even for class 1. In a competitor we may use any
[vertex names](Crown/Merit.lean) consistent around triangles.
If two different cycles are given the same name, separating them
can only improve each count. This lets us work with the list of
[all triangle corners](Crown/Foot.lean) counted with
multiplicity. Each count is twice its incoming-edge counterpart.

[Shelling the disks](cert/shelling.py) writes all 11,047
proposed fillings as an initial triangle followed by additions
along one or two consecutive boundary edges. The Python test
recovered the degree and signed power data of every filling.
The [kernel checks](#verified-disk-tables) cover all the marked and oriented versions.

In Lean, use directed polygon boundaries on rays. Every ray
appears once along with its reverse. A [potential](Crown/Fill.lean)
at an incoming ray equals its value at the outgoing ray plus the
edge paint modulo two. The values at the end of one ray and start
of the next must agree around each boundary. If $L N$ is one
such polygon, split it by a fresh chain $M$ into $L\bar M$ and
$M N$. Exactness of the coloring passes [both ways](Crown/Glue.lean).
One way extends the paint with the prescribed parity on the new
chain. The other extends the potential along it. Conversely,
[freshness follows](Crown/Seam.lean) directly from the two
polygons being part of a tiling. No assumption about the other
identifications of boundary positions enters here.

When all polygons are triangles, [the directed version](Crown/Order.lean)
agrees with the original coloring definition. Read negative
triangles backwards with all three directions reversed. Every
legal directed triangle [normalizes](Crown/Normalize.lean)
into a row of the original kind starting in color $x$. Thus a
[complete directed tiling](Crown/Compare.lean) is a valid
competitor with the same two costs and the same or better vertex
counts after separating coincident names.

### Formal construction of a disk

A [port](Crown/Port.lean) stores a color, a vertex name and
a signed sum for one position on the rim. Between two consecutive
midpoints we take that step in the recorded color. Lean proves
the [one-edge attachment](Crown/Rise.lean) in reverse by
cutting off a triangle on two exposed edges. The two given frames
determine the frame on the new chord. In the [two-edge attachment](Crown/Fall.lean)
a vertex becomes interior, so the sum after closing it must be zero.
Read backwards, a pair of new edges is determined by one edge.
The [construction theorem](Crown/Build.lean) works in every
exterior that agrees with the ports. It accounts for every new
corner and for the sum of any function of sign and label.

[Open a hole](Crown/Uncover.lean) by taking out a triangle
and [growing](Crown/Dig.lean) across one or two edges at a time.
The cost of the [comparison](Crown/Hole.lean) uses only the
changed triangle counts and the change to the list of vertex visits.

### Octahedron

The four triangles centered at a plain face determine a
[hexagonal boundary](Crown/Petals.lean). If the opposite
labels are available, realize them by simultaneous flips.
The [other half](Crown/Turnover.lean) has the same signed
labels and the same boundary data in order. The [six names](Crown/OctSix.lean)
are distinct. The three central degrees lose two and the three
outer degrees gain two. [Lean proves](Crown/Octahedron.lean)
that the number of central sixes cannot exceed the number of
outer fours. If they tie and some outer degree is at least eight,
at least one central degree must be at least ten. This stronger
test is available in both classes.

## Cutting at a repeated sum

Take two bounding spokes of a proper even sector at one vertex.
If its signed sum vanishes, [their frames agree](Crown/Sector.lean).
Exchange the two rays at their far ends in the triangle list.
The sector is now [a vertex cycle](Crown/Part.lean).
If a binary coloring disagrees on the two spokes, the gradient
of the indicator of that cycle changes exactly one of the two
bits. Integrate the corrected coloring using the old diagram,
then [add the gradient back](Crown/Exchange.lean). This
proves the new diagram still has the coloring property. No
triangle changes its sign or label, so it is again a minimum.

Use the empty list, which was not a vertex name before, for the
[separated sector](Crown/Survivors.lean) and give the two
far vertices a common name. For degrees $n,u,v$ and sector length
$h$ the change is to $h,n-h,u+v$. [The comparison](Crown/Split.lean)
can neither increase the degree counts in lexicographic order nor
give a new cancellation or a new four adjacent to a four inside
the sector. [An unknown high neighbor](Crown/Truncate.lean)
may safely be counted as degree eight at a loss. At a ten split
into four and six with exactly one outer four, the other endpoint
has degree six.

## Reading an entire star

Store the sorted [label list](Crown/Tone.lean) with repetitions.
At a spoke with one four let $i$ be the color at the other end.
The list on one side is the [pair](Crown/Pairing.lean) consisting of
the actual label on that side and the other label with $i$ added by xor.
A proposed reading that gives the same pair changes either both labels
or neither. At a four the changes thus agree all around it. At a larger
vertex each neighboring four occurs at just one spoke, so [one choice
of flips](Crown/Read.lean) realizes the whole reading.

If a four is visible at both ends of an edge, those ends have different
colors and must occur [consecutively](Crown/Near.lean) around the four.
The label at the resulting shared triangle determines the choice there.
Consequently [one set of flips](Crown/Combine.lean) works at two
adjacent vertices or all three corners of a face provided the readings
agree at the common triangles.

## Opening adjacent stars

A [boundary occurrence](Crown/Bay.lean) specifies an outgoing
ray and a sector length. [Fill the rest of the sector](Crown/Close.lean)
by going around this vertex, starting at the incoming edge. Each
step uses one of the two attachment lemmas. Simplicity makes the
different spokes distinct until the last triangle closes up the fan.

For [two centers](Crown/TwoStars.lean) of degrees $n,m$ this
leaves two segments of lengths $n-2,m-2$. For [three centers](Crown/ThreeStars.lean)
each length is the corresponding degree minus three. The first
position on each segment has three corners in the disk and each
other position has two. A four on a two-center boundary [cannot
recur](Crown/Mark.lean), even if other vertices do. So one can
[include its full star](Crown/Extend.lean). This covers all
the shapes in the two sets of disk data.

## The executable disk test

[Clues](Crown/Clues.lean) record a signed spoke with its
destination color, mark and the two adjacent labels. Lean computes
the [two or three segments](Crown/Sketch.lean) directly from
these lists, including the [optional addition](Crown/Extra.lean)
of a four. It also has an [interpreter](Crown/Program.lean)
for the proposed replacement. The interpreter starts with a single
triangle and attaches one triangle at a time, checking all interior
sums. The [profile comparison](Crown/Match.lean) requires the
same colors and signed sums position by position.

In a tie, count corners at degree four. At each marked visit debit
four corners if the width grows, and otherwise the amount by
which it falls. An unmarked vertex carries no cost. This
[bound](Crown/Account.lean) still works when the rim repeats.
Give each new interior vertex its own fresh name. If the new
interior fours pay for the old ones and more than cover all
debits, this is a strict improvement. [The replacement theorem](Crown/Replace.lean)
excludes the actual readings.

## Verified disk tables

The [star test](Crown/Spell.lean) recovers actual readings from
lists. [Agreement at each common edge](Crown/Couple.lean)
then allows the full replacement argument. Lean replays the numerical
data for each resulting exclusion, including rotations of the colors and
both reading directions. The [table theorem](Crown/Certified.lean)
applies to every minimum. Its axiom report lists only
`propext`, `Classical.choice` and `Quot.sound`.

| Class | Original disks | Packets checked by the kernel |
|---|---:|---:|
| 1 | 3 | 216 |
| 5 | 11,044 | 66,264 |

Class 1 has 36 ways of marking the three pairs before the six symmetries.
The [packet converter](cert/packets.py) and [batch writer](cert/shards.py)
can regenerate the inputs with `python3 -B cert/shards.py 1 5`
from `lean`. Each [packet](Crown/Packets.lean)
is just an integer. All checks are part of the Lean build, using
`decide +kernel` with at most 64 records per declaration.

## Generating stars

At a non-four, [record](Crown/Atom.lean) the two marks on
each side of a face along with its label list. This has only 16
possibilities once the two colors are given. The marks must agree
on a common spoke. Across an unmarked spoke the lists are disjoint.
Across a mark they are related by xor with the center color. When
doubling a contribution, take the sum of the two possible entries,
counting repetitions. The difference from using a particular reading
[cancels across every pair](Crown/Average.lean).
[Lean proves](Crown/Words.lean) that the resulting enumeration
includes every short star. The [four case](Crown/FourList.lean)
uses the label and type at the first gap.

## The class 1 accounts

The [neighbor catalogue](Crown/Socket.lean) is indexed by the two
lists incident at a spoke and the four flags in its two triangles.
[Compatibility](Crown/Compatible.lean) follows from disjointness,
the local octahedron theorem and agreement across the outside edge.
The [tag](Crown/Role.lean) remains fixed when we move the anchor.

For a [plain triangle](Crown/Corner.lean) each corner with a
neighboring six sees the opposite exterior list. If both neighbors
are high, that list is omitted from the price key. In both cases
the vertex and triangle read the same entry. The
[finite test](Crown/PlainCases.lean) either gives a nonnegative
total or recognizes the center of a patch and bounds any high
corner's payment. Candidate prices come from
[the integer converter](cert/prices1.py). Their meaning is fixed
by [Lean functions](Crown/Book.lean).
The [degree-four check](Crown/FourCases.lean) lists the cycles of
four neighbors and the exterior list on each intervening edge. Each
payer sees [the same price](Crown/Window.lean) as its four.
[One inequality](Crown/FourBill.lean) bounds the total and two
others give the end costs at a patch with one high corner.
[Minimum cost walks](Crown/RimCases.lean) give both patch bounds
even with repeated rim positions. The [compiled checks](CrownCheck/Faces.lean)
use Lean's `native_decide` and trust its compiler. These additional
dependencies are recorded by `#print axioms`.

At each vertex retain all ordinary charges. Where a three-face rim
payment is possible, [add the positive part](Crown/Spend.lean)
of its difference from those charges. The neighbors at the two
ends of this sector have a repeated zero somewhere and are not
fours. The internal neighbors are a four and a rectangular six,
neither of which meets these two conditions. Thus two eligible
sectors never overlap. Lean [recovers the same payments](Crown/Transfer.lean)
from the lists used in the expense search.

## Expenses in class 1

Every non-four contributes [a closed walk](Crown/Journey.lean).
Through degree ten, [pick a starting spoke](Crown/SmallRoots.lean)
of minimum rank among actual boundaries. Every required boundary is
an actual one. This allows the finite test to skip cost optimization
at a more expensive rank. The check that the prices are present still
runs everywhere. The [cost search](Crown/Sweep.lean) keeps the
largest expense reaching each state at each position.

From degree twelve on there are [28,716 directed arcs](Crown/HighCases.lean)
on 748 states. Their losses against the rate 4/5 plus a potential
difference are nonnegative. At degrees 12 through 28 the sum of the
steps is zero as well. [Start at a lowest prefix](Crown/Lowest.lean)
and split the walk within one face of halfway. Run the
[search](Crown/Heights.lean) on the graph and its actual reverse
with negated steps. [Every under-budget half](Crown/Reachable.lean)
is retained or improved, and
[joining the halves](Crown/Crossing.lean) gives the required
lower bound on total loss. [The budget theorem](Crown/Budgets.lean)
applies to every non-four, even a vertex of nonzero sum. The
[small](CrownCheck/Small.lean) and [large](CrownCheck/High.lean)
numerical theorems use `native_decide`.

## Summing the class 1 transfers

The kernel [identifies the rectangular six](Crown/KernelRect.lean)
from its corner code and the adjacent lists. A rectangle has
[only one eligible starting position](Crown/Rectangle.lean).
The [two sectors](Crown/Rim.lean) along its outer plain zero
supply consecutive rim payments with [matching edge codes](Crown/Junction.lean).
Credit the rectangle with its exact unused budget. This
[cancels](Crown/Relief.lean) its ordinary payments, even if
their sum is negative. Each high corner supplies the two end terms
and a central charge. [Both patch bounds](Crown/PatchBound.lean)
now follow from the finite tests.

The [outer triangles](Crown/Landing.lean) cannot be central
triangles or other selected outer triangles. A four sees
[its own label](Crown/FourTotal.lean) at most once, and
[the two sorts of rim payment](Crown/BonusTotal.lean) have
disjoint images. [Total income](Crown/Income.lean) after
deducting half a unit per spoke at every four is nonnegative.
Summing the [vertex budgets](Crown/VertexSum.lean) bounds the
same total by the sum of the degrees minus six per vertex, in
scaled units. [Euler's inequality](Crown/FinishOne.lean)
makes this strictly negative. There is no nonzero charged diagram.

## Matching triangles in class 5

[Five.Tree](Five/Tree.lean) gives the matching-tree bound. A
match follows sides by their colors. Only the root needs an initial
midpoint alignment. [Correspond](Five/Correspond.lean) orients
one sphere against the other and transports the matching pairs through
a change of edge numbers. [Splice](Five/Splice.lean) proves the
first gluing using parity on both spheres and the free constant in a
potential. [Duo](Five/Duo.lean) and [Prune](Five/Prune.lean)
track which pairs already share an edge and which will share one once
their parent is removed. [Graft](Five/Graft.lean) adds the costs.
A tree of 23 triangles would decrease area. One of 22 with fewer than
seven zeros would preserve area and decrease the number of nonzero labels.

The four [44-face models](Five/Model00.lean) are generated by
[orbs.py](cert/orbs.py). Each passes the [model checker](Five/Schema.lean)
directly in the Lean kernel. For parity, [Paint](Five/Paint.lean)
integrates along a supplied path to the start of each edge. Each claim
of path independence comes with a sum of triangle boundaries modulo two.
For the midpoints, [Motion](Five/Motion.lean) checks all 52 possible
first coordinates in the affine action. The second coordinate enters
additively. The label and six samples on the first edge already
distinguish all 44 faces. Surjectivity ensures that a common change
of input coordinates preserves this distinction. This suffices in
place of testing all vertex cosets.

## Matching on a partial view

[Sight](Five/Sight.lean) addresses a triangle by a word of
side crossings from a root. A constraint tells its tone, records
a neighboring address, or identifies two addresses. [Overlay](Five/Overlay.lean)
merges matching addresses and propagates the equality to the neighboring
faces on every side known on both. The invariant interprets every
address by the actual walk on the sphere, including addresses not yet
in the table. A fuel limit can only leave less information.

[Atlas](Five/Atlas.lean) certifies all three choices of the
starting color on each 44-face model. [Explore](Five/Explore.lean)
follows the graph in tandem with a model, retaining at most one visit
to each model face. [Reject](Five/Reject.lean) proves that a
successful match or a tone conflict is impossible. [Look](Five/Look.lean)
interprets this search on the genuine signed rows.
[Wheel](Five/Wheel.lean) builds constraints from a circular list,
[Forced](Five/Forced.lean) completes the neighboring fours,
[Rose](Five/Rose.lean) includes any known neighboring stars, and
[Combined](Five/Combined.lean) matches two such records across
one edge. Each reading is allowed its own direction.

## Indexing the small stars of class 5

[Spokes](Five/Spokes.lean) compares the views from the two ends of
a spoke, allowing either sense at each end. [Window](Five/Window.lean)
reads the same description from three consecutive neighbors and the
exterior lists at a four. [Splitting](Five/Splitting.lean)
allows any feasible reading, with a partial list of known degrees
at the neighbors.

A center of degree at most ten can choose a starting spoke and sense to
occur in a list of [2,801 stars](cert/base5.txt). This follows from
[Anchor](Five/Anchor.lean) and the compiled check
[basis_table](FiveCheck/Basis.lean). The list gives 2, 58, 298,
and 2,443 representatives at degrees four, six, eight and ten.

[Relative](Five/Relative.lean) proves the catalog covers all
possible low neighbors in all coordinates. [Choices](Five/Choices.lean)
tests the spoke, rim edge and triangle, and the possible exterior tones
at fours. [Rounds](Five/Rounds.lean) proves that a genuine
neighborhood at a low center occurs among the resulting circular
readings. Finally [columns_table](FiveCheck/Columns.lean)
checks the catalog and verifies that every generated low neighborhood
can be retrieved unchanged via the index supplied by
[columns5.py](cert/columns5.py). The check uses `native_decide`.
The indices address 109,871 low records. A slot for a low star
uses twelve bits. Each site in a low record uses another five bits
for the exterior tone, set to the singleton zero at a six.

## Edge numbers and tags

[Tie](Five/Tie.lean), [Flank](Five/Flank.lean) and
[Blocked](Five/Blocked.lean) prove the octahedron test on both
sides of the spoke, including the extra degree information in the tie
case. [Shores](Five/Shores.lean) enumerates each flank of a
high-high edge. In the remaining cases a low endpoint supplies the key
via [Tiles](Five/Tiles.lean). [Keys](Five/Keys.lean) gives
the coverage theorem. The [compiled check](FiveCheck/Keys.lean)
verifies all lookups in the proposed dictionary of 37,058 keys.

[Codes](Five/Codes.lean) gives the positive magnitude $16e+m$ and
proves that it decodes to the original tagged edge. The two ends have
opposite signed numbers. [Pace](Five/Pace.lean) and
[Tags](Five/Tags.lean) prove that the list of tagged variants of
each low record includes its actual cyclic sequence of signed numbers.

## Pooling vertices

[Rigid](Five/Rigid.lean) verifies that the rectangular six and the E
four each determine a unique ray and direction. [Turn](Five/Turn.lean),
[Identify](Five/Identify.lean) and [Brace](Five/Brace.lean)
prove how to reach their neighbors. The E four reads in the opposite
sense to the rectangles. [Hubs](Five/Hubs.lean) chooses one
representative per selected face, starting at color x if all three
corners are rectangular. [Separate](Five/Separate.lean) and
[Families](Five/Families.lean) prove the partition of the sphere.

[Meet](Five/Meet.lean) overlays the group with a further
neighborhood. [directory_table](FiveCheck/Directory.lean) checks
the 416 proposed singleton exclusions, the position of the E four
and the lookup of medium stars. [GroupList](Five/GroupList.lean)
allows all starts at a group of six vertices. [Wedge](Five/Wedge.lean)
and [Fit](Five/Fit.lean) prove the internal and rim incidences.
[Batches](Five/Batches.lean) checks the matching of signed codes
along internal edges.

## High centers

[Medium](Five/Medium.lean) builds a cyclically layered graph
from three consecutive tagged neighbors. [MediumRead](Five/MediumRead.lean)
proves coverage. [Direction](Five/Direction.lean) recovers a
chosen sense at either end of an edge. [Long](Five/Long.lean)
uses this to generate the transitions for all higher degrees.
[Trip](Five/Trip.lean) proves that the actual transitions form
a closed walk. The state numbers are hashes of the shared data.
Any collisions add walks and leave the upper bounds valid.

## Class 5 pruning and low budgets

[Parcels](Five/Parcels.lean) and [positions](Five/Positions.lean) assign every vertex to a single group or singleton and put its spokes in order. [Occupy](Five/Occupy.lean) proves that an external edge is external at both ends. [Support](Five/Support.lean) proves by induction that all genuine descriptions survive three passes of [pruning](Five/PruneGraph.lean). At a medium vertex two rounds of deleting transitions without predecessors or successors are enough for the estimates. This avoids a second computation of reachability around the entire circle.

The compiled experiment leaves 622,424 low rows, 4,525,298 medium transitions and 145,124 long transitions. Lean tries additional cyclic descriptions for the full groups. The row count exceeds the Python count by 30,358. [LocalCost](Five/LocalCost.lean) reads prices from [the same integer data](../hard/proof/search/crown5/prices.txt) via [PriceFile](Five/PriceFile.lean). Testing all low rows gives maximum excess zero, with 179 ties. The [combined theorem](FiveCheck/Budgets.lean) checks the required bounds again.

## Corners and high vertices in class 5

[Address](Five/Address.lean) assigns each spoke and each corner a unique address in the partition. The corner before a spoke is read in the local sense, which can be different at different vertices. [Reports](Five/Reports.lean) relates these geometric incidences to the [tables](Five/Corners.lean). [AngleSum](Five/AngleSum.lean) sums the three prices of each triangle and the four prices incident to a selected edge. Assigning every corner to its unique opposite edge prevents double counting. The compiled [tests](Five/FaceCost.lean) pass with 446,960 corners and 3,903 distinct triples up to exchange of the outer spokes.

[History](Five/History.lean) remembers the last code when that code could affect a joint price or be followed by a selected code. After a selected code it remembers two codes. [Expansion](Five/Expansion.lean) and [OneTurn](Five/OneTurn.lean) prove that a closed walk lifts to the graph with this extra memory and has the right price, including the triples which are charged one spoke later. [TurnBound](Five/TurnBound.lean) proves the estimate at eight and ten given the maximum-price calculation. The compiled trial finds 12 tight stars at eight and four at ten, on a total of 5,548,470 transitions with prices.

## The remaining high degrees in class 5

[Potential](Five/Potential.lean) constructs an integer potential by two searches and tests it on each arc. [Least](Five/Least.lean) proves that choosing the smaller centered entry preserves the alternating sum. [Depth](Five/Depth.lean) uses two sets of minima. The first allows either endpoint to vary. The second fixes the starting point and goes halfway in each direction. [Admit](Five/Admit.lean) and [Limits](Five/Limits.lean) show when it is safe to prune. [Recovery](Five/Recovery.lean) proves the recursion can reconstruct every affordable pair of paths. [Threshold](Five/Threshold.lean) proves detection starting at minimum height.

The compiled tests give 1,500, 22 and 14 candidate walks at degrees 12, 14 and 16. There are none at 18, 20, 22 or 24. All candidates fail [LongCuts](Five/LongCuts.lean). [Transitions](Five/Transitions.lean) proves that a real vertex must pass those tests after every cyclic rotation. [Telescope](Five/Telescope.lean) sums the potential differences and proves the estimate from degree twelve to infinity. [HighCost](Five/HighCost.lean) combines this with the calculations at eight and ten.

## Paying for the edges and rims of class 5

The tests in [Pairs](Five/Pairs.lean) establish each pair exclusion
from incompatibility or from the absence of a possible third corner after
earlier exclusions. [Sides](Five/Sides.lean) compares the adjacent
faces in the coordinates at the positive end. The run checks 106,512
direct exclusions and 2,352 indirect ones, in both orientations.

[Charges](Five/Charges.lean) keeps 3,129,488 distinct extra charges.
A negative sum of two facing charges must come from an excluded pair.
The check covers 714,542 low cases before grouping identical pins, 5,246
high-low cases and no high-high cases. [HighPost](Five/HighPost.lean)
supplies the three neighbors needed to justify using these records even
at a high center. [EdgeSum](Five/EdgeSum.lean) cancels the basic
fees and bounds the extra ones.

Each positive deduction at a missing rim payment is tested against both
adjacent pins with the same corner code. [Request](Five/Request.lean)
uses a six and a four to identify the corner, and the spoke ending at
the six identifies the group uniquely. [Missing](Five/Missing.lean)
excludes an unpaid deduction. [RimSum](Five/RimSum.lean) drops any
nonnegative surplus. [Conservation](Five/Conservation.lean) combines
the four sums. [Euler](Five/Euler.lean) now bounds the same total
below by zero and above by a positive multiple of the strictly negative sum
of degrees minus six per vertex. This establishes `NoCharge five` from the checked disks and six
finite computations.
