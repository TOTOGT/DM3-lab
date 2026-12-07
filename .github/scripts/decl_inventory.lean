import Lean
open Lean

/-!
R8 diagnostic: elaborated declaration inventory of an import environment.
usage: lean --run decl_inventory.lean OUT MODE SPEC IMPORT...
  MODE = prefix : SPEC = comma-separated module-name roots; list the constants declared in modules whose first component is in SPEC
  MODE = list   : SPEC = file with one module name per line; list the constants declared in those modules
Output (tab separated): full name, kind, declaring module, private|pub, internal|user.
Read-only; it imports modules exactly as `import` does (same duplicate-name check) and never writes an olean.
-/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | outf :: mode :: spec :: roots =>
    let wantMods : Std.HashSet String ←
      if mode == "list" then do
        let txt ← IO.FS.readFile spec
        pure (Std.HashSet.ofList (txt.splitOn "\n" |>.filter (· ≠ "")))
      else pure {}
    let wantRoots : Std.HashSet String :=
      if mode == "prefix" then Std.HashSet.ofList (spec.splitOn "," |>.filter (· ≠ "")) else {}
    let env ← importModules (roots.toArray.map fun m => { module := m.toName }) {} 0
    let sel (m : Name) : Bool :=
      if mode == "list" then wantMods.contains m.toString
      else wantRoots.contains m.getRoot.toString
    let h ← IO.FS.Handle.mk outf .write
    let mut cnt := 0
    for (n, ci) in env.constants.map₁ do
      match env.getModuleIdxFor? n with
      | none => pure ()
      | some i =>
        let m := env.header.moduleNames[i.toNat]!
        if sel m then
          let priv := if isPrivateName n then "private" else "pub"
          let internal := if n.isInternal then "internal" else "user"
          h.putStrLn s!"{n.toString false}\t{kindOf ci}\t{m}\t{priv}\t{internal}"
          cnt := cnt + 1
    h.flush
    -- module list of the whole environment, for the shared-dependency check
    let h2 ← IO.FS.Handle.mk (outf ++ ".modules") .write
    for m in env.header.moduleNames do h2.putStrLn m.toString
    h2.flush
    IO.println s!"constants listed: {cnt}; imported modules: {env.header.moduleNames.size}"
    return 0
  | _ =>
    IO.eprintln "usage: decl_inventory OUT MODE SPEC IMPORT..."
    return 2
