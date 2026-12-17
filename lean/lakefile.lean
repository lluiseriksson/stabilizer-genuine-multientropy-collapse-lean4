import Lake
open Lake DSL

package «stabilizer-gm» where
  version := v!"1.0.0"

@[default_target]
lean_lib «StabilizerGM» where
  roots := #[`StabilizerGM]
