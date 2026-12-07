# Quantum Information and Quantum Computing in Lean

## Library layout

`QuantumLib/Core/` contains the shared library. Import `QuantumLib.Core` to use it
without loading the imported project developments.

`QuantumLib/LeanQEC/` and `QuantumLib/LeanQIT/` hold the imported Lean-QEC and Lean-QIT
developments, and the `import-lean-quantum` branch stages `QuantumLib/LeanQuantum/` in the
same way. Their theory and examples stay in those folders; reusable infrastructure can move into Core. Each project
imports Core as needed, and Core does not import the project folders. Core is written in Lean's module
system (`module`, `public import`), like physlib, so that projects using the module system can
import any of it. Declaration
namespaces are kept independently of these module paths.
