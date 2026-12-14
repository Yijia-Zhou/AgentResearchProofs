import Lean.CoreM
import Lean.Util.Path

open Lean

namespace KernelFrames

def checked (env : Environment) (decl : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 decl none (doCheck := true) with
  | .ok next => return next
  | .error err => throw <| IO.userError (← (err.toMessageData {}).toString)

def natural (s : String) : IO Nat := do
  let some x := s.toNat? | throw <| IO.userError "Invalid natural number"
  return x

def frame (env : Environment) (line : String) : IO Environment := do
  let name :: lanes :: depth :: values := line.splitOn " " | throw <| IO.userError "Incomplete frame"
  let n ← natural lanes
  let k ← natural depth
  let xs ← values.mapM natural
  if xs.length != 17 then throw <| IO.userError "Expected eight midpoints, eight widths and a radius"
  let ns := name.toName
  let nat := mkConst ``Nat
  let nlist := mkApp (mkConst ``List [.zero]) nat
  let rawNat (x : Nat) : Expr := .lit (.natVal x)
  let word (x : Nat) := mkApp2 (mkConst `PN4.CrossLeaf.FrameWords.expand16) (rawNat k) (rawNat x)
  let list (ys : List Nat) := ys.foldr (fun x tail =>
    mkApp3 (mkConst ``List.cons [.zero]) nat (word x) tail) (mkApp (mkConst ``List.nil [.zero]) nat)
  let defn (suffix : Name) (ty val : Expr) : Declaration := .defnDecl {
    name := ns ++ suffix, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe }
  let env ← checked env (defn `mids nlist (list (xs.take 8)))
  let env ← checked env (defn `widths nlist (list ((xs.drop 8).take 8)))
  let env ← checked env (defn `radius nat (word (xs.getD 16 0)))
  let computation := mkApp4 (mkConst `PN4.CrossLeaf.Full.checkModel) (rawNat n)
    (mkConst (ns ++ `mids)) (mkConst (ns ++ `widths)) (mkConst (ns ++ `radius))
  let yes := mkConst ``Bool.true
  let prop := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) computation yes
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) yes
  checked env (.thmDecl { name := ns ++ `numeric, levelParams := [], type := prop, value := proof })

def moduleEnv (base : Environment) (dir : System.FilePath) (name : String) : IO Environment := do
  let input ← IO.FS.readFile (dir / (name ++ ".words"))
  let lines := input.splitOn "\n" |>.map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  if lines.isEmpty then throw <| IO.userError s!"Empty input for {name}"
  lines.foldlM frame (base.setMainModule name.toName)

end KernelFrames

/-- Construct ordinary definitions and closed reflexivity terms. Each call to `checked`
requires the stock Lean kernel to validate the declaration before it enters the output. -/
def main (args : List String) : IO Unit := do
  let source :: destination :: names := args | throw <| IO.userError "Expected INPUT OUTPUT MODULE..."
  if names.isEmpty || names.length > 4 || names.eraseDups.length != names.length then
    throw <| IO.userError "Expected one to four distinct output module names"
  let some sysroot ← IO.getEnv "LEAN_SYSROOT" | throw <| IO.userError "Set LEAN_SYSROOT to the pinned installation"
  initSearchPath (System.FilePath.mk sysroot)
  let imports : Array Import := #[{module := `Init}, {module := `Init, isMeta := true},
    {module := `PN4.CrossLeafComputed}, {module := `PN4.CrossFrameWords}]
  let base ← importModules imports {} (trustLevel := 0) (leakEnv := true) (loadExts := false)
  let dir := System.FilePath.mk source
  let dest := System.FilePath.mk destination
  let tasks ← names.mapM fun name => IO.asTask (prio := .dedicated) (KernelFrames.moduleEnv base dir name)
  let envs ← tasks.mapM (fun t => IO.ofExcept t.get)
  IO.FS.createDirAll dest
  for (name, env) in names.zip envs do writeModule env (dest / (name ++ ".olean"))
