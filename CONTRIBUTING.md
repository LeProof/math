# Adding results and corrections

Use [entry 001](preprints/eulerian-majority/) as a worked example. Give each new result the next unused number and a short, stable directory name. Keep the number and paths when a manuscript changes.

## A new result

1. Add the manuscript PDF, its editable source, any inputs needed to build it, and a README under `preprints/<name>/`. Include a citation, the manuscript date, the exact claim, and links to the relevant prior results. Identify what is new, what is conditional, and what remains unresolved.
2. Explain the decisive idea in the [index](README.md). Link the paper, its evidence, and a short discovery note when the research record supports one. Attribute the work and distinguish contributions made during a campaign from later additions.
3. Where applicable, put the formalization in `lean/<name>/`. Pin the toolchain, expose a short statement, and map the manuscript claims to declarations. Explain what remains outside the formalization. For finite computations, include the inputs, checker, expected output, and the argument that the computation covers the required domain.
4. Build from a clean copy and follow the reader instructions. Check the PDF, relative links, citations, and the scope of every verification claim. Include only material intended for publication. Exclude credentials, raw model sessions, private correspondence, and machine-specific state.

## A correction

Record the date, affected claim, nature of the change, and a link to the previous revision in the paper's README. Update the index and verification instructions if the scope changed. If the argument has an unresolved gap, flag it at both entry points and identify the last supported conclusion. Preserve earlier editions through their Git commits.
