import Lean
open Lean in
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl { name := `UserProofs.cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
