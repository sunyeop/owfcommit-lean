# Reading and rebuilding the proof map

[한국어 대응표](../ProofMap.ko.md) · [Offline HTML](https://raw.githubusercontent.com/sunyeop/owfcommit-lean/main/docs/ProofMap.ko.html)

The Korean map compares the manuscript with the formal proofs. On GitHub,
right-click **Offline HTML** and save the link as `ProofMap.ko.html`.
In a local checkout, open [the HTML file](../ProofMap.ko.html) in a
browser with MathML support. The page embeds
the cited sources, the relevant proof paths and the intermediate source
excerpts. Searching, comparing files and following a path work offline.
The Markdown and TeX links download the embedded files for this revision.
GitHub links in the Lean pane open the corresponding `lean-v3` source.

Press `/` to search. A citation opens the corresponding source range.
When a paragraph or table row cites both the manuscript and Lean, the
viewer shows them together. Use **증명 경로** to select a declaration
and expand the intermediate steps. The arrow keys move between groups
of citations. Press Escape to return to the article.

## What a path shows

[PaperReferences.lean](PaperReferences.lean) extracts project references
from declaration types and bodies, including opaque values, inductive
types, constructors and recursor rules. [PaperRanges.lean](PaperRanges.lean)
uses Lean's source ranges. Both read the same built environment.

[paper_paths.py](paper_paths.py) finds a shortest path. For names with
multiple definitions in different modules, it keeps only references
common to all copies. The HTML viewer uses body references and the
first reachable starting point in [map_routes.py](map_routes.py).
A path establishes that a proof or definition uses a declaration.
To compare mathematical arguments one must also read the statements,
parameters and inequalities. Some generated declarations have no
unique location. A missing path in the viewer only means that the
selected roots and matching rules produced none.

The separate [dependency audit](../../lean/checks/Dependencies.lean)
traces external dependencies and checks the allowed axioms.

## Rebuild

Use the [project toolchain](../../lean/lean-toolchain) and run the
following from the `lean/` directory after `lake build`.

```sh
lake env lean -j1 -DwarningAsError=true ../docs/map/PaperReferences.lean
lake env lean -j1 -DwarningAsError=true ../docs/map/PaperRanges.lean
python -X utf8 ../docs/map/paper_paths.py --body-only XorHybrid.parity_dephasing_telescope
python -X utf8 ../docs/map/test_paper_paths.py
```

The two JSON Lines files go to `.lake/`. To render the page, use
Python 3.11 or later with `markdown-it-py` 4 and `beautifulsoup4`,
plus Node.js and KaTeX 0.16.25. The renderer calls KaTeX only at build
time to emit MathML. It needs no external scripts or fonts at run time.

```sh
python -m pip install "markdown-it-py>=4,<5" beautifulsoup4
npm install --prefix .lake/map-html katex@0.16.25
python -X utf8 ../docs/map/render_map.py
python -X utf8 ../docs/map/check_routes.py
```

Use `--katex` to point the renderer to another installation of the same
KaTeX version. The checker compares the embedded Markdown digest, file
contents, line ranges, declaration locations and proof edges with the
local sources and the two extracts.

To exercise the viewer in a local Chrome installation, run

```sh
npm install --prefix .lake/map-html playwright-core@1.56.1
node ../docs/map/check_viewer.cjs
```

The [browser test](check_viewer.cjs) disables network access and opens
the page at desktop and phone widths. It checks citations, proof paths,
source excerpts, search and keyboard navigation. Set `CHROME_PATH` to
use a specific Chromium executable.
