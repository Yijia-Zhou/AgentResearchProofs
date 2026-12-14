import Lean.CoreM
import Lean.Compiler.NoncomputableAttr
import Lean.Util.Path

open Lean

namespace DomainKernel

def checked (env : Environment) (decl : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 decl none (doCheck := true) with
  | .ok next => return next
  | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)

def hexRow (s : String) : IO Nat := do
  unless s.startsWith "0x" && (s.endsWith "," || s.endsWith "]") && s.length > 3 do
    throw <| IO.userError "Malformed domain record literal"
  let mut n := 0
  for c in ((s.drop 2).dropEnd 1).toString.toList do
    let k := c.toNat
    if 48 ≤ k && k ≤ 57 then n := 16*n+(k-48)
    else if 97 ≤ k && k ≤ 102 then n := 16*n+(k-87)
    else throw <| IO.userError "Malformed hex digit"
  return n

def recordsDef (env : Environment) (name : Name) (value : Expr) : IO Environment := do
  let env ← checked env (.defnDecl {
    name := name, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat),
    value := value, hints := .regular 1, safety := .safe })
  return addNoncomputable env name

def allOk (env : Environment) (name : Name) (xs proof : Expr) : IO Environment :=
  let result := mkApp3 (mkConst ``List.all [.zero]) (mkConst ``Nat) xs (mkConst `PN4.DomainInt.verify)
  let prop := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) result (mkConst ``Bool.true)
  checked env (.thmDecl {name, levelParams := [], type := prop, value := proof})

def moduleEnv (base : Environment) (dir : System.FilePath) (name : String) : IO Environment := do
  let src ← IO.FS.readFile (dir / (name ++ ".lean"))
  let literals := (src.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith "0x")
  if literals.isEmpty || literals.length > 2048 then throw <| IO.userError "Invalid domain block length"
  let rows ← literals.mapM hexRow
  let ns := `PN4.Certificate.Domain ++ name.toName
  let nat := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [.zero]) nat
  let reflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut env := base.setMainModule name.toName
  let mut rest := rows
  let mut parts : List (Expr × Expr) := []
  for i in [:((rows.length+127)/128)] do
    let (chunk, remaining) := rest.splitAt 128
    rest := remaining
    let dataName := ns ++ Name.mkSimple ("chunk" ++ toString i)
    let value := chunk.foldr (fun x tail => mkApp3 (mkConst ``List.cons [.zero]) nat (.lit (.natVal x)) tail) nil
    env ← recordsDef env dataName value
    let proofName := dataName ++ `ok
    env ← allOk env proofName (mkConst dataName) reflTrue
    parts := (mkConst dataName, mkConst proofName) :: parts
  let (xs, hxs) := parts.foldl (fun (ys,hy) (chunk,hchunk) =>
    (mkApp3 (mkConst ``List.append [.zero]) nat chunk ys,
     mkApp4 (mkConst `PN4.DomainInt.appendVerified) chunk ys hchunk hy)) (nil,reflTrue)
  env ← recordsDef env (ns ++ `records) xs
  allOk env (ns ++ `all_ok) (mkConst (ns ++ `records)) hxs

end DomainKernel

def main (args : List String) : IO Unit := do
  let source :: destination :: names := args | throw <| IO.userError "Expected SOURCES OUTPUT MODULE..."
  if names.isEmpty || names.length > 4 || names.eraseDups.length != names.length then
    throw <| IO.userError "Expected one to four distinct module names"
  let some sysroot ← IO.getEnv "LEAN_SYSROOT" | throw <| IO.userError "Set LEAN_SYSROOT to the pinned installation"
  initSearchPath (System.FilePath.mk sysroot)
  let imports : Array Import := #[{module := `Init},{module := `Init,isMeta := true},{module := `DomainKernelJoin}]
  let base ← importModules imports {} (trustLevel := 0) (leakEnv := true) (loadExts := false)
  let tasks ← names.mapM fun s => IO.asTask (prio := .dedicated) (DomainKernel.moduleEnv base source s)
  let envs ← tasks.mapM (fun t => IO.ofExcept t.get)
  let out := System.FilePath.mk destination
  IO.FS.createDirAll out
  for (s, env) in names.zip envs do writeModule env (out / (s ++ ".olean"))
