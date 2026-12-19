# Paper

`main.tex` is a short paper about the Lean proof in this repository (class `amsart`, pdfLaTeX only).
`references.bib` has the references. `main.pdf` is a build of the paper. The paper is licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).

## Build

Requirements: a TeX distribution with `pdflatex`, `bibtex` and `latexmk`, and the packages `amsart`,
`inputenc`, `fontenc`, `lmodern`, `geometry`, `amssymb`, `array`, `microtype`, `booktabs`, `xcolor`,
`listings`, `url` and `hyperref` (all in TeX Live). No shell escape is needed.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode main.tex   # build main.pdf
latexmk -c                                        # remove the auxiliary files
```

A submission of the source (for example to arXiv or Hexagon) also needs `main.bbl`, which `bibtex`
writes during the build. The auxiliary files, including `main.bbl`, are not kept in this directory.
