# Working in theorums

Each discovery is a thread under `threads/<project>/<id>/`. Everything a machine needs is in
`thread.toml`; everything a person needs is in `notes.md` beside it.

## Start a thread

1. Make the folder; its name is the `id`.
2. Write `notes.md` first: the question, the claim, and what would refute it.
3. Fill `thread.toml`. Pin the tool you check with, by commit, never by branch.
4. Add the artefact (proof, payload, proposal) and the receipt of its check.
5. `python3 -m tools.theorums lint` must pass before you commit.

## Rules

* Keep claims where they can be read: `claim` in the manifest, the argument in `notes.md`.
* A thread with no receipt is `draft` or `running`. A thread with `status = "verified"` has a
  receipt named in `verify.receipt`.
* Never put a credential in a file. `submit.credential_env` names an environment variable.
* Never submit anything without being asked: `submit` is a dry run unless `--send`.
* A negative result is a result: `status = "abandoned"`, with the reason in `notes.md`.
* Copy nothing from someone else's work into a thread that will be submitted.

## Adding a project

Write `projects/<project>/{check,judge,submit,publish}.py` with `run(folder, manifest, ...)`,
add the project name to `PROJECTS` in `tools/theorums.py`, and document it in its README.
