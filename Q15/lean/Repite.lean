import Lean
/-! Vuelve a pasar por el nucleo cada declaracion de un modulo ya compilado. No confia en el elaborador. -/
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let some a := args.head? | throw <| IO.userError "falta modulo"
  let mod := a.toName
  let (md, _) ← readModuleData (← findOLean mod)
  let mut nuevas : Std.HashMap Name ConstantInfo := {}
  for n in md.constNames, ci in md.constants do
    nuevas := nuevas.insert n ci
  let env ← importModules md.imports {} 0
  let mut raros := 0
  for (n, ci) in nuevas do
    if ci.isUnsafe || ci.isPartial then
      raros := raros + 1; IO.println s!"no segura: {n}"
    match ci with
    | .axiomInfo _ => IO.println s!"AXIOMA {n}"
    | _ => pure ()
  let _ ← env.replay nuevas
  IO.println s!"{mod}: {nuevas.size} declaraciones repetidas en el nucleo; no seguras {raros}"
  return 0
