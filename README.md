# Monochromatic cliques in random geometric colourings

Mack Grenfell · 20 December 2026 · [Read the preprint](output/pdf/main.pdf)

Suppose every vertex receives a random direction in high dimension. You can use any common rule to colour an edge from the inner product of its endpoints, even one that changes rapidly with the inner product. Can you keep large monochromatic cliques out of the graph?

For dimension growing faster than the clique size, the answer is almost surely no on the exponential scale of the classical random colouring. The conclusion survives vertex deletion. For instance, with at least $2^{0.6k}$ vertices, a colour fixed in advance still contains a clique of size $k$ after any deletion of up to 16% of the vertices, with probability tending to one.

[Theorem 1](output/pdf/main.pdf) gives the general deletion bound and an exponential probability estimate. Theorem 2 sharpens the sample size when the dimension grows faster than the square of the clique size. Both results allow several Gaussian or spherical vectors per vertex and private randomness on each edge. They concern the typical output of a specified class of rules. Exceptional colourings and the general diagonal Ramsey lower bound are outside their scope.

## Checking the paper

* Compile [main.tex](main.tex) with pdfLaTeX three times to resolve references. It needs no external figures or bibliography.
* In a Mathlib project using Lean 4.35.0 and the corresponding Mathlib release, run `lake env lean Checks.lean`. Compare with [checks.log](checks.log).
* [Checks.lean](Checks.lean) proves five auxiliary statements. Four concern the choice of a Gaussian shift, and one concerns a weighted count after vertex deletion. Both main theorems rely on written proofs.
* Run `shasum -a 256 -c SHA256SUMS` from the repository root to verify the files as released.

The mathematics and text were generated with AI under Mack Grenfell’s direction. OpenAI Codex prepared this version and reviewed the argument. Earlier reviews by Claude Fable and Gemini Neon XHigh covered parts of the work. No human mathematical verification, peer review or priority claim.
