import Lake
open Lake DSL

package «Kamea» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Kamea» where
  srcDir := "."
