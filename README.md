# Ghostbox: Executable semantics for microarchitectural attacks

[![tests](https://github.com/jovanbulck/ghostbox/actions/workflows/test.yml/badge.svg)](https://github.com/jovanbulck/ghostbox/actions/workflows/test.yml)

**Try it in your browser: <https://vanbulck.net/ghostbox/>**

An interactive web page to experiment with the formal processor model from
F. Piessens, *Transient Execution Attacks*, IEEE Security & Privacy 21(5), 2023.
The original publication is on [IEEE Xplore](https://ieeexplore.ieee.org/document/10242213);
an [author version PDF](paper/piessens-transient-execution-attacks-2023.pdf) is included in this repository.
It is meant for teaching: students in a course on microarchitectural attacks can step through
executions, play the attacker, and find leaks themselves.

- **In-order CPU**: step through the sequential semantics.
- **Out-of-order CPU**: you are the attacker and choose every fetch (and prediction), execute and commit,
  within the rules of the model, and watch instructions execute transiently.
- **Leakage**: the constant-time model (program counter, instruction fetches, memory addresses), each switchable.
- **Non-interference**: two runs that differ only in secrets, driven by the same attacker moves;
  a bounded exhaustive search finds a shortest counterexample.

Examples include a constant-time and a leaky password check, and Spectre v1 (with two mitigations), v2 and v4.
The URL encodes the program, settings and trace, so "Copy shareable link" gives exercise links.

## License

[AGPL-3.0](LICENSE). Bundled icons: [Font Awesome Free](https://fontawesome.com) (see `vendor/fontawesome/LICENSE.txt`).
