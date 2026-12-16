# Paper: first draft

`main.tex` is a first draft of a short paper about the Lean proof in this repository (class `amsart`,
pdfLaTeX only). `references.bib` has the references. `main.pdf` is a build of the draft.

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

## Draft markers

- `% TODO(check): ...` (comment): a statement to verify against the sources before publication.
- `% TODO(author): ...` (comment): a decision for the author.
- `\TODO{...}` (red in the PDF): a placeholder, for example the numbers of the clean build and the
  repository URL.

List them with `grep -n "TODO" main.tex references.bib`.

The section on faces of length 17 starts with the comment
`% NOTE: tell Heckman and Krakovski before publication`.

The comments in `main.tex` and `references.bib` refer to internal project notes. Remove them before
the source is uploaded anywhere (arXiv, for example, publishes the source with its comments).
