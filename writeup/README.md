# Write-up

An expository account of the whole proof: the problem, the statistic `ζ`, every proof (including
the results that the paper cites from the literature), the computational checks and the Lean
formalization. The Lean docstrings in `../ZetaLis/` follow its numbering. Appendix C relates it
to the numbering of the paper.

| File | What it is |
|---|---|
| `zeta_lis_writeup.pdf` | Typeset document (30 pages, A4) |
| `zeta_lis_writeup.md` | Source (Markdown with TeX math); renders on GitHub |
| `zeta_lis_writeup.tex` | LaTeX version generated from the source; compiles with `pdflatex` (packages amsmath, amssymb, array, geometry, hyperref, lmodern) |
| `zeta_lis_writeup.html` | HTML version, from which the PDF was printed |
| `build.py` | Regenerates the `.tex` and `.html` files from the `.md` source and runs basic LaTeX checks |

To rebuild after editing the source, run `python3 build.py`, then print `zeta_lis_writeup.html`
to PDF with a Chromium-based browser. `build.py` supports a fixed set of TeX commands and stops
with `unknown TeX command` on anything else.

The HTML uses the fonts `fonts/NotoSans.ttf`, `fonts/NotoSans-Italic.ttf` and
`fonts/SourceCodePro-Regular.ttf` if they are present, and system fonts otherwise. They are not
included here; the PDF used Noto Sans and Source Code Pro from `github.com/google/fonts`.

The scripts behind the computational checks (Section 13) are available from the author.
