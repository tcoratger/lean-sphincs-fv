import Lake
open Lake DSL

package «lean-sphincs-fv»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "9628260d5355f7ab5cee0583c1923646150d0fc1"
-- The scheme, its Keccak-256 and its security theorems.
require leansphincs from git "https://github.com/ethereum/lean-sphincs" @ "1758c48e152ca22317b8e680242301505db44a19" / "formal"

@[default_target]
lean_lib LeanSphincsFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true

/-- The check of the axioms of the main theorems. -/
lean_lib Checks where
  requiresModuleSystem := true
