import Std.Data.TreeMap
/-! Las tablas de conteo, rehechas en Lean con otra formula para los invariantes:
dim Inv = (numero de pesos 0) - (numero de pesos 2) del producto tensorial. -/
namespace Conteo
/-- multiplicidades de peso: el indice i es el peso i - s, con s la suma de etiquetas -/
def pesos : List Nat → Array Int
  | [] => #[1]
  | n :: r => Id.run do
      let v := pesos r
      let mut w : Array Int := Array.replicate (v.size + 2*n) 0
      for i in [0:v.size] do
        for k in [0:n+1] do
          w := w.modify (i+2*k) (· + v[i]!)
      return w
def inv (a : List Nat) : Nat :=
  let s := a.foldl (·+·) 0
  if s % 2 = 1 then 0 else
    let v := pesos a
    (v.getD s 0 - v.getD (s+2) 0).toNat
/-- enlaces del toro de lado 2: (vertice, vecino, paridad de cruce) -/
def enlaces (d : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut r := #[]
  for x in [0:2^d] do
    for j in [0:d] do
      r := r.push (x, x ^^^ (1 <<< j), if (x >>> j) % 2 = 1 then 1 <<< j else 0)
  return r
abbrev Tabla := Std.TreeMap (List Nat) Nat (compareOfLessAndEq · ·)
structure Red where
  L : Nat
  en : Array (Nat × Nat × Nat)
  cierra : Array (List (Nat × List Nat))   -- vertices que se completan en cada enlace, con sus enlaces
  J : Array Nat
def red (d : Nat) (J : List Nat) : Red := Id.run do
  let en := enlaces d
  let L := en.size
  let inc := fun x => (List.range L).filter fun l => en[l]!.1 = x || en[l]!.2.1 = x
  let mut c : Array (List (Nat × List Nat)) := Array.replicate L []
  for x in [0:2^d] do
    let i := inc x
    c := c.modify (i.foldl max 0) ((x, i) :: ·)
  return ⟨L, en, c, J.toArray⟩
/-- recorre las etiquetas; combustible = enlaces que faltan -/
def rec (R : Red) (Emax : Nat) : Nat → Nat → Array Nat → Nat → Nat → Nat → Nat → Tabla → Tabla
  | 0, _, _, E, e, p, I, t => t.alter [E, e, p, I] fun o => some (o.getD 0 + 1)
  | f+1, i, n, E, e, p, I, t =>
    (List.range (Emax - E + 1)).foldl (fun t v =>
      let n' := n.push v
      let I' := (R.cierra[i]!).foldl (fun a (x, ls) => if a = 0 then 0 else
        a * inv ((R.J[x]! :: ls.map (n'[·]!)).filter (· ≠ 0))) I
      if I' = 0 then t else
        rec R Emax f (i+1) n' (E+v) (if v % 2 = 1 then e ^^^ (R.en[i]!).2.2 else e) (p*(v+1)) I' t) t
def tabla (d Emax : Nat) (J : List Nat) : List (List Nat) :=
  let R := red d J
  (rec R Emax R.L 0 #[] 0 0 1 1 ∅).toList.map fun (a, b) => a ++ [b]
end Conteo
