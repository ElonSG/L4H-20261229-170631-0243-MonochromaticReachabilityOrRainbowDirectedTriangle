# Monochromatic reachability or a rainbow directed triangle in a three-colored tournament

## Original statement

In every tournament whose arcs are colored from a palette of three colors, must there be either a rainbow directed triangle or a vertex $v$ from which every other vertex is reachable by a monochromatic directed path?

## Source or original work

Bill Sands, Norbert W. Sauer and Robert E. Woodrow posed the three-color problem in 1982. The Garden uses paths out of the selected vertex. The tournament and arc-color conventions follow @LAPRAI in Open Math Agents.

## Definitions and assumptions

A tournament is a finite nonempty directed graph with no loops and exactly one arc between each pair of distinct vertices. A monochromatic path follows the arcs and has just one color. Paths to different destinations may use different colors. A rainbow directed cycle has pairwise distinct arc colors. Colors in a palette may be unused.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Monochromatic reachability or rainbow triangles

https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles

Paper 6b28b53200602689732f5279 / 8 / root

SHA-256: 7980e38b99ca5b9d1e2a8e438b2600c1d3f7e7e6bb6d7f4e2888c06cecab2b44

Open Problem Garden 1808, first highlighted problem, three available colors

Problem Let $ G $ be a tournament with edges colored from a set of three colors. Is it true that $ G $ must have either a rainbow directed cycle of length three or a vertex $ v $ so that every other vertex can be reached from $ v $ by a monochromatic (directed) path?
