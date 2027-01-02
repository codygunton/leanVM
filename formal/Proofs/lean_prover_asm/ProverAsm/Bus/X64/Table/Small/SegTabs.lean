module

public import ProverAsm.Bus.X64.Table.Small.FromFn
public import ProverAsm.Bus.X64.Table.Small.TailTabs

/-!
# `message_small`: the stretches around the calls, as checks

`goS`: each leaf of a walk either has a condition of `bad`, or stops as `stop` says, with the given registers, frame words and places. The phases of the function's control code: with
the GOT slot of one of the library's functions (`gotP`), with the two argument words (`argP`), one row copied (`cpP`), and one vector stored (`vsP`).
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term)
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- A call returns to `r`. -/
def retIs (r : Nat) : Stop → Bool
  | .call _ i => i == r
  | .callAt _ i => i == r
  | _ => true

/-- **The check of a stretch** from `i` to `stop`. -/
def goS (p : Ph) (cs : List Nat) (i : Nat) (stop : Stop) (r : Nat) (ch : List Reg64) (regs : List (Reg64 × Sym)) (mem : List (Nat × Sym)) (bad : List (SBool × Bool)) (tab tab' : Tab) : Bool :=
  stFree none (p.S []) && match run code (jumpTable code) cs i (p.S []) with
  | some lv => lv.all fun lf ↦ retIs r lf.stop && (lf.conds.any (fun c ↦ bad.any fun c' ↦ decide (c = c')) ||
      (decide (lf.stop = stop) && writesWithin lf.S p.lim && sameRegs (p.S []) lf.S ch && regs.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) &&
        mem.all (fun q ↦ decide (symAt lf.S (.mem 0 q.1) = some q.2)) && (tabAt tab lf.S (tab'.map (·.1))).any (sameT · tab')))
  | none => false

/-- A stretch with the GOT slot of `l`. -/
def gotP (l : Label) (sp : Nat) (lim : List (Nat × Nat × Nat)) : Ph where
  sizes := [1448, 8]
  ro := [1]
  labels := [(gotLabel l, 1)]
  words := [⟨1, 0, 8, .label l⟩]
  regs := [(.rsp, .ptr 0 sp)]
  lim := lim

/-- A stretch with the frame alone. -/
def frP (sp : Nat) (lim : List (Nat × Nat × Nat)) : Ph where
  sizes := [1448]
  ro := []
  regs := [(.rsp, .ptr 0 sp)]
  lim := lim

/-- A stretch with the two argument words. -/
def argP (lim : List (Nat × Nat × Nat)) : Ph where
  sizes := [1448, 16]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.ptr 0 1456, 1, 8)]
  lim := lim

/-- One row copied: its vector (region `1`), its eight scalars (region `2`). -/
def cpP : Ph where
  sizes := [1448, 192, 192]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.bin .add .W64 (.reg .r13) (.reg .rbx), 1, 184), (.bin .add .W64 (.load 0 8 8) (.reg .rbx), 2, 184)]
  lim := [(0, 216, 224), (0, 440, 448), (0, 472, 480), (0, 504, 512), (0, 536, 544), (0, 568, 576), (0, 600, 608), (0, 632, 640), (0, 664, 672), (0, 696, 704), (0, 728, 736), (2, 0, 192)]

/-- One vector stored at `(r, R14)`. -/
def vsP (r : Reg64) : Ph where
  sizes := [1448, 192]
  ro := []
  regs := [(.rsp, .ptr 0 8)]
  bounds := [alignFact 1 32]
  aliases := [(.bin .add .W64 (.reg r) (.reg .r14), 1, 0)]
  lim := [(1, 0, 192)]

/-- The eight scalars from `o` in region `r`, named. -/
def esTab (r o : Nat) : Tab := (List.range 8).flatMap fun l ↦ (List.range 3).map fun c ↦ (.mem r (o + 24 * l + 8 * c), nmT (3 * l + c))

/-- The words of the register `q` are zero. -/
def isZ (s : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)

end

end ProverAsm.Bus.X64.Table.Small
