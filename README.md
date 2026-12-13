# Formal Verification of Bit-Fixing Routing on Hypercube Graphs

Final project for **CSCI 1715: Formal Proof and Verification** at Brown University.

**Author:** Qianyun Gong

**Development repository:** https://github.com/GQYzzzz/HypercubeRouting

The development repository is currently private. The submitted source files can be built independently of access to that repository.

This project implements deterministic bit-fixing routing on hypercube graphs in Lean 4 and proves its path validity, destination correctness, and shortest-path optimality using Mathlib.

**Status:** All three core verification goals are proved, and `lake build` passes. The project contains no `sorry`, `admit`, or custom axiom declarations. The arbitrary-coordinate-order extension is also proved. It covers every permutation of the coordinates, including every possible outcome of a random shuffle.

## Main result and where to find it

For every dimension `d : Nat` and every source and target `s t : Vertex d`, bit-fixing routing produces a nonempty sequence starting at `s`, following hypercube edges, and ending at `t`. Its edge count equals the Hamming distance between `s` and `t`, and is no greater than the length of **any** walk from `s` to `t`.

The central optimality theorem is **`bitFixingRoute_shortest`** in [ShortestPath.lean](HypercubeRouting/ShortestPath.lean). The companion theorems `bitFixingRoute_valid`, `bitFixingRoute_reaches_target`, and `routeLength_eq_hammingDistance` establish validity, arrival, and the exact length. Together these are the three original verification goals.

The extension's bundled theorem **`bitFixingRouteInOrder_correct_of_perm`** in [ArbitraryOrder.lean](HypercubeRouting/ArbitraryOrder.lean) establishes all these guarantees for any permutation of the coordinates. More generally, the component results allow repeated coordinates and require only that every initial mismatch is included.

To review the project, start with the definitions in `Hypercube.lean` and `BitFixing.lean`, then read `PathValidity.lean`, `Correctness.lean`, and `ShortestPath.lean` in that order. `ArbitraryOrder.lean` shows how the same auxiliary proofs support the extension. The statements and proof ideas are summarized below.

## Build

The project uses **Lean 4.36.0** and **Mathlib v4.36.0**, specified in `lean-toolchain` and `lakefile.toml`. Exact dependency revisions are recorded in `lake-manifest.json`.

With Lean's `elan` toolchain manager installed, run the following from the project root:

```sh
lake build
```

The default target imports all six project modules through `HypercubeRouting.lean`. The first build may need network access to obtain the toolchain and dependencies.

The latest verification completed successfully. Non-blocking linter warnings remain concerning module declarations, module documentation, and copyright headers.

## Mathematical model

A vertex of the d-dimensional hypercube is a binary string of length d, represented as a function:

```lean
def Vertex (d : Nat) := Fin d → Bool
```

`Fin d` indexes coordinates from 0 through d − 1; `false` and `true` represent bits 0 and 1. In displayed strings, coordinates increase from left to right.

The **Hamming distance** `hammingDistance u v` counts the coordinates at which `u` and `v` differ. Two vertices are adjacent exactly when this distance is 1:

```lean
def Adjacent {d : Nat} (u v : Vertex d) : Prop :=
  hammingDistance u v = 1
```

The graph `hypercube d : SimpleGraph (Vertex d)` uses this relation, together with proofs of symmetry and the absence of self-loops.

## Modeling choices and why

| Choice | Reason |
| --- | --- |
| Represent vertices as `Fin d → Bool` | The type enforces exactly `d` valid coordinate positions. Updating one coordinate is a function definition, and vertex equality can be proved coordinate by coordinate using function extensionality. No separate list-length invariant is needed. |
| Define Hamming distance as `(Finset.univ.filter (fun i => u i ≠ v i)).card` | This directly counts mismatches. Finite-set arguments express how fixing one bit removes exactly one mismatch and establish the triangle inequality. |
| Use Mathlib's `SimpleGraph` with adjacency equal to distance one | This matches a hypercube edge exactly and reuses Mathlib's `Walk` type to state optimality against arbitrary competing walks. Symmetry and absence of self-loops are proved when constructing the graph. |
| Return a list of vertices, with a separate `IsChain` proof | This keeps the executable routing function simple while proving that consecutive vertices form edges. Endpoints are specified using `head?` and `getLast?`; edge count is list length minus one, with nonemptiness proved separately. |
| Recurse over a finite coordinate list and skip matching bits | Structural recursion gives termination directly. Skipping matching bits avoids recording a stationary step, which would not be an edge in a loopless graph. |
| Maintain coverage of all remaining mismatches | This invariant is sufficient for arrival and exact length. It does not assume sorted coordinates, so the proofs also apply to arbitrary orders, including repetitions. |
| Compare route length with every `Walk s t` | This states shortest-path optimality directly, even against walks containing repetitions, without requiring a separate graph-distance definition. |

## Routing algorithm

`fixBit u t i` creates a new vertex whose coordinate `i` matches target `t`, preserving all other coordinates. The algorithm examines coordinates in increasing order, skips matching bits, and fixes each mismatching bit.

For example:

```text
Source: 0101
Target: 1011

0101 → 1101 → 1001 → 1011
```

The route has four vertices and three edges, matching the initial Hamming distance of 3.

The implementation exposes:

| Definition | Purpose |
| --- | --- |
| `fixBit u t i` | Set one coordinate to its target value |
| `routeAux u t coords` | Process a supplied coordinate list recursively |
| `bitFixingRoute s t` | Process `List.finRange d`, covering all coordinates in order |
| `routeLength s t` | Count edges as the generated list's length minus one |

The output is a list of vertices containing the source and destination. Equal endpoints produce a singleton list and zero edges. Dimension zero is supported. Recursion terminates structurally because each call processes the tail of the coordinate list.

## Verified properties

All declarations below are in the `HypercubeRouting` namespace and are available after:

```lean
import HypercubeRouting
open HypercubeRouting
```

### 1. Path validity

```lean
theorem bitFixingRoute_valid {d : Nat} (s t : Vertex d) :
    (bitFixingRoute s t).IsChain (hypercube d).Adj
```

Every consecutive pair of generated vertices is connected by a hypercube edge. Supporting theorems `bitFixingRoute_head?` and `bitFixingRoute_ne_nil` establish that the route starts at the source and is nonempty.

The proof inducts on the coordinate list. A matching coordinate contributes no move. A mismatching coordinate contributes one legal edge, followed by the recursively valid route.

### 2. Destination correctness

```lean
theorem bitFixingRoute_reaches_target {d : Nat} (s t : Vertex d) :
    (bitFixingRoute s t).getLast? = some t
```

The final vertex is the target. The auxiliary proof maintains a coverage invariant: every coordinate still differing from the target belongs to the remaining coordinate list. When that list is empty, no mismatches remain, and function extensionality gives equality with the target.

### 3. Shortest-path optimality

```lean
theorem routeLength_eq_hammingDistance {d : Nat} (s t : Vertex d) :
    routeLength s t = hammingDistance s t

theorem bitFixingRoute_shortest {d : Nat} (s t : Vertex d)
    (p : (hypercube d).Walk s t) :
    routeLength s t ≤ p.length
```

The proof has two parts:

1. Each actual move removes exactly one mismatch. Induction gives a route with `hammingDistance s t + 1` vertices, hence exactly `hammingDistance s t` edges.
2. Hamming distance satisfies the triangle inequality. Induction on any hypercube `Walk` shows that its length is at least the Hamming distance between its endpoints.

Combining them shows that no walk with the same endpoints is shorter. Competitor walks may repeat vertices or edges.

## Extension: arbitrary coordinate order

`bitFixingRouteInOrder s t order` processes a caller-supplied list of coordinates, and `routeLengthInOrder s t order` counts its edges. The original `bitFixingRoute` is the instance with `order = List.finRange d`.

For example, order `[2, 0, 3, 1]` gives:

```text
0101 → 0111 → 1111 → 1011
```

Coordinate 3 already matches and is skipped. This differs from the increasing-order route but still has length 3.

The main extension theorem, `bitFixingRouteInOrder_correct_of_perm`, assumes `order.Perm (List.finRange d)`. For every such permutation it proves that the route starts at the source, follows legal edges, ends at the target, has length equal to Hamming distance, and is no longer than any walk with the same endpoints.

The more general component theorems require only coverage of the initial mismatches:

```lean
∀ i : Fin d, s i ≠ t i → i ∈ order
```

Matching coordinates may be omitted, and repeated coordinates are allowed: revisiting a corrected coordinate adds no move. `routeLengthInOrder_eq_of_covers` shows that any two covering orders have equal route length. These results reuse the original auxiliary induction proofs, whose coverage invariant never required increasing order.

This is a universal correctness result for arbitrary order, including every possible outcome of a random shuffle. It does not implement a random-number generator or assert a probability distribution. Random sampling that omits a mismatching coordinate does not satisfy the arrival guarantee. Computable examples in `ArbitraryOrder.lean` check a shuffled route, repeated coordinates, and an incomplete order.

## Project structure

| File | Contents |
| --- | --- |
| `HypercubeRouting.lean` | Entry point importing every project module |
| `HypercubeRouting/Hypercube.lean` | Vertices, Hamming distance and basic properties, adjacency, and `SimpleGraph` |
| `HypercubeRouting/BitFixing.lean` | Single-bit updates and their properties, routing algorithm, and route length |
| `HypercubeRouting/PathValidity.lean` | Source, nonemptiness, and consecutive-edge validity proofs |
| `HypercubeRouting/Correctness.lean` | Coverage invariant and destination correctness |
| `HypercubeRouting/ShortestPath.lean` | Triangle inequality, exact route length, arbitrary-walk lower bound, and optimality |
| `HypercubeRouting/ArbitraryOrder.lean` | Arbitrary-order routing, coverage and permutation guarantees, order-independent length, and examples |

## Verification scope and checks

The main theorems quantify over every natural-number dimension and every pair of vertices. Separate local Lean checks also confirmed the example route, equal endpoints, zero dimensions, a one-dimensional move, a mismatch only at the last coordinate, and all coordinates differing. Those scratch checks are not included in the repository; the general proofs are checked by `lake build`.

The generated route is represented by a vertex list with an `IsChain` proof. This project does not separately construct a `SimpleGraph.Path` object or prove a `Nodup` theorem for that list. Its verified specification is consecutive-edge validity, correct endpoints, and minimal edge count relative to every `Walk` with those endpoints.

An axiom audit of the three main theorems reports only `propext`, `Classical.choice`, and `Quot.sound`, which are standard Lean foundations. There is no `sorryAx` dependency or project-specific axiom. Classical reasoning and two local elaboration settings are used in proofs; the routing definitions remain executable, and proofs are checked by Lean's kernel.

The three core verification goals and the arbitrary-order extension are complete. Connectivity corollaries and counting shortest paths remain possible future extensions.
