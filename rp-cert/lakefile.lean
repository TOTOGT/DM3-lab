import Lake
open Lake DSL

package RPCert where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

require RamanujanPetersson from git
  "https://github.com/AxiomMath/RamanujanPetersson.git" @
    "dd91d581966c5c49e9b1221afe2530e326718dba"

@[default_target]
lean_lib RPCert
