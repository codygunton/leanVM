module

public import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev

/-! Scratch: the addresses that a walk cannot place. -/

namespace ProverAsm.Bus.X64.Sort.Cells
open NativeRustcX64 NativeRustcX64.Sym

public meta section

partial def sh : Sym → String
  | .lit n => if n ≥ 2 ^ 63 then s!"(.lit (2 ^ 64 - {2 ^ 64 - n}))" else s!"(.lit {n})"
  | .reg r => s!"(.reg {repr r})"
  | .label l => s!"(.label {repr l})"
  | .load r o n => s!"(.load {r} {o} {n})"
  | .bin o w a b => s!"(.bin {repr o} {repr w} {sh a} {sh b})"
  | .un o w a => s!"(.un {repr o} {repr w} {sh a})"
  | .ite _ a b => s!"(ite _ {sh a} {sh b})"
  | .retAddr => "ret"
  | _ => "?"

def rm {w} : RegOrMem w → List AddrExpr
  | .mem a => [a]
  | _ => []
def opm {w} : Operand w → List AddrExpr
  | .regOrMem a => rm a
  | _ => []
def av {w} : AvxRegOrMem w → List AddrExpr
  | .mem a => [a]
  | _ => []

def memsOf : Directive → List AddrExpr × Nat
  | .instr (.regular _ w op) => (match op with
    | .mov d s | .add d s | .sub d s | .and d s | .or d s | .xor d s | .adc d s | .sbb d s => (show List AddrExpr from rm d) ++ opm s
    | .cmp a b | .test a b => rm a ++ opm b
    | .cmovcc _ _ s => rm s
    | .movzx _ s => rm s
    | .call (.mem a) => [a]
    | _ => [], w.bits / 8)
  | .instr (.avx _ w op) => (match op with
    | .vmovups d s => av d ++ av s
    | .vpermpd d s _ => av d ++ av s
    | _ => [], w.bits / 8)
  | _ => ([], 0)

/-- Runs straight from `i`, both ways at a branch, giving each unplaced address a region of its own; prints them. -/
partial def probeGo (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (first : Bool) (i : Nat) (S : SState) (acc : Array String) (fuel : Nat) : Array String :=
  if fuel = 0 then acc.push "fuel" else
  if !first && cuts.contains i then acc.push s!"at {i}" else
  match code[i]? with
  | none => acc.push "end"
  | some d =>
    match stepD d S with
    | some (S', .fall) => probeGo code jt cuts false (i + 1) S' acc (fuel - 1)
    | some (S', .jump _) => match jt.lookup i with | some j => probeGo code jt cuts false j S' acc (fuel - 1) | none => acc.push s!"out {i}"
    | some (S', .cond _ _) =>
      let acc := probeGo code jt cuts false (i + 1) S' (acc.push s!"[{i} no") (fuel - 1)
      let acc := acc.push s!"] [{i} yes"
      match jt.lookup i with | some j => (probeGo code jt cuts false j S' acc (fuel - 1)).push "]" | none => acc.push s!"out {i}]"
    | some (_, .call l) => acc.push s!"call {l} at {i}"
    | some (_, .ret _) => acc.push s!"ret at {i}"
    | none =>
      let (ms, n) := memsOf d
      let as := ms.filterMap (S.addr ·)
      match as.find? (fun a => (S.access a n).isNone) with
      | some a =>
        let (x, o) := match a with | .bin .add .W64 x (.lit c) => if (S.basePtr a).isNone ∧ False then (x, c) else (a, 0) | a => (a, o0)
        let r := S.regions.length
        probeGo code jt cuts false i { S with regions := S.regions ++ [n], aliases := (x, r, (o : Int)) :: S.aliases } (acc.push s!"{r}: {i} size {n}: {sh a}") (fuel - 1)
      | none => acc.push s!"stuck at {i}"
where o0 := 0

def probe (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (rs : List Rg) : String :=
  "\n".intercalate (probeGo code jt cuts true i (S0 rs) #[] 3000).toList

/-- The code with its indices. -/
def listing (code : List Directive) (a b : Nat) : String :=
  "\n".intercalate (((code.zipIdx.drop a).take (b - a)).map fun (d, i) => s!"{i} {(toString (repr d)).replace "NativeRustcX64." ""}")

end

end ProverAsm.Bus.X64.Sort.Cells
