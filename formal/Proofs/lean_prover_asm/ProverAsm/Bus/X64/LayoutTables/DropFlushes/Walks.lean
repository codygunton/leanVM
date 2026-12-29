module

public import ProverAsm.Runtime.X64.HeapRun
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.HeapRun
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>`: the cuts and the walks

The function frees a `Flushes` in place: first the pushes, then the pulls. Each is a `Vec<Vec<Form>>`. A loop goes over
its rows: `drop_glue::<[Form]>` on the row's forms, then `free` of the row's buffer. After the loop the outer buffer is
freed, the second one with a tail call.

`false` names the loop over the pushes (directives 17 to 35), `true` the one over the pulls (44 to 69). Region 0 is the
frame: 8 bytes for a callee's return address, 56 of pushed registers and one unused slot, and the return address.
Region 1 is `free`'s GOT slot, region 2 the `Flushes` (48 bytes), region 3 a row's header. Ghosts: 30 the `Flushes`, 31
the outer buffer, 32 the row's header, 33 the number of rows left, 35 the row's buffer, 36 the row's
header after the row is freed.
-/

namespace ProverAsm.Bus.X64.LayoutTables.DropFlushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HeapRun
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes (code)

set_option Elab.async false

@[expose] public section

/-- The frame, and `free`'s slot. -/
def site : Site where
  fsz := 64
  size := 72
  dirt := [(8, 64)]
  got := ["free"]
  rod := []

/-- The code's jumps up to its return. -/
def jt : List (Nat × Nat) :=
  [(12, 31), (15, 21), (20, 31), (27, 17), (30, 17), (33, 36), (40, 58), (43, 48), (47, 58), (54, 44), (57, 44),
    (60, 70)]

/-- The directives where a walk ends. -/
def cuts : List Nat := [21, 26, 30, 36, 48, 53, 57]

/-- For the walks after the drop of a row's forms, which end before a branch that is not taken. -/
def cutsF : List Nat := 17 :: 44 :: cuts

/-- The caller's registers, and their slots in region 0. -/
def saved : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- The slots' words. -/
def savedW : List Write := saved.map fun p => ⟨0, p.2, 8, .var p.1.idx⟩

/-- The start. -/
def cE : Cut2 := site.cut 0 ((.rdi, .ptr 2 0) :: saved.map fun p => (p.1, .var p.1.idx)) [] (ret := 36)
  (rs := [(30, 48)]) (ro := [2]) (sp := 64)

/-- The registers that both loops keep. -/
def regsL : List (Reg64 × Sym) := [(.rbx, .ptr 2 0), (.r13, .var 33), (.r14, .label "free"), (.r15, .var 31)]

/-- **A turn of a loop**: a row's header at region 3. -/
def cH (x : Bool) : Cut2 := site.cut (cond x 48 21) ((.rbp, .ptr 3 0) :: regsL) savedW (ret := cond x 53 26)
  (rs := [(30, 48), (32, 24)]) (ro := [2])

/-- After the drop of the row's forms. -/
def cF (x : Bool) : Cut2 := site.cut (cond x 53 26) ((.rbp, .ptr 3 0) :: (.r12, .var 35) :: regsL) savedW
  (ret := cond x 57 30) (rs := [(30, 48), (32, 24)]) (ro := [2])

/-- After the `free` of the row's buffer. -/
def cN (x : Bool) : Cut2 := site.cut (cond x 57 30) ((.rbp, .var 36) :: regsL) savedW (ret := 36)
  (rs := [(30, 48)]) (ro := [2])

/-- After the `free` of the pushes' buffer. -/
def cM : Cut2 := site.cut 36 [(.rbx, .ptr 2 0)] savedW (rs := [(30, 48)]) (ro := [2])

sym_walk wE := run code jt cuts cE.i cE.S
sym_walk wH0 := run code jt cuts (cH false).i (cH false).S
sym_walk wH1 := run code jt cuts (cH true).i (cH true).S
sym_walk wF0 := run code jt cutsF (cF false).i (cF false).S
sym_walk wF1 := run code jt cutsF (cF true).i (cF true).S
sym_walk wN0 := run code jt cuts (cN false).i (cN false).S
sym_walk wN1 := run code jt cuts (cN true).i (cN true).S
sym_walk wM := run code jt cuts cM.i cM.S

/-! ## What the walks show -/

/-- `free`'s argument and the state of RSP at a call. -/
def argOk (S : SState) (rdi : Sym) : Bool := S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some rdi

/-- The row's buffer, its number of forms and its capacity, as a walk loads them. -/
def rowPtr : Sym := .load 3 8 8
@[inherit_doc rowPtr] def rowLen : Sym := .load 3 16 8
@[inherit_doc rowPtr] def rowCap : Sym := .load 3 0 8

/-- The offset of a `Vec` of rows in the `Flushes`. -/
def vo (x : Bool) : Nat := cond x 24 0

/-- The number of rows is not zero. -/
def lenZ (x : Bool) : SBool × Bool :=
  (.cmp .eq .W64 (.bin .and .W64 (.load 2 (vo x + 16) 8) (.load 2 (vo x + 16) 8)) (.lit 0), true)

/-- The ghosts at a loop's first turn. -/
def sigS (x : Bool) : List (Nat × Sym) :=
  [(31, .load 2 (vo x + 8) 8), (32, .load 2 (vo x + 8) 8), (33, .load 2 (vo x + 16) 8)]

/-- The ghosts at a loop's next turn. -/
def sigN : List (Nat × Sym) := [(32, .bin .add .W64 (.var 36) (.lit 24)), (33, .bin .sub .W64 (.var 33) (.lit 1))]

/-- The last row is done. -/
def lastC : SBool := .cmp .eq .W64 (.bin .sub .W64 (.var 33) (.lit 1)) (.lit 0)

/-- A leaf at a loop's head. -/
def headOk (A : Cut2) (x : Bool) (σs : List (Nat × Sym)) (lf : Leaf) : Bool :=
  lf.stop == .at (cH x).i && sigOk σs && edgeOk2 σs A (cH x) site.n0 lf.S (limF site)

theorem start_walk (x : Bool) : ∃ lv, run code jt cuts (cond x cM cE).i (cond x cM cE).S = some lv ∧
    retsOk lv (cond x cM cE).ret = true ∧
    (lv.all fun lf => lf.conds.contains (lenZ x) || headOk (cond x cM cE) x (sigS x) lf) = true := by
  cases x
  · exact ⟨_, wE, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, wM, by decide +kernel, by decide +kernel⟩

/-- The call of `drop_glue::<[Form]>`. -/
def dropLabel : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout4FormEBG_"

theorem head_walk (x : Bool) : ∃ S, run code jt cuts (cH x).i (cH x).S = some [⟨[], S, .call dropLabel (cF x).i⟩] ∧
    (argOk S rowPtr && S.reg .rsi == some rowLen && writesWithin S (limF site) &&
      callOk2 [(35, rowPtr)] [] [] (cH x) (cF x) (cF x).rs.length S (limF site) [] []) = true := by
  cases x
  · exact ⟨_, wH0, by decide +kernel⟩
  · exact ⟨_, wH1, by decide +kernel⟩

theorem forms_walk (x : Bool) : ∃ lv, run code jt cutsF (cF x).i (cF x).S = some lv ∧
    retsOk lv (cF x).ret = true ∧ (lv.all fun lf =>
    lf.conds.contains (.cmp .eq .W64 rowCap (.lit 0), true) || lf.stop == .call "free" (cN x).i &&
      argOk lf.S (.var 35) && writesWithin lf.S (limF site) &&
      callOk2 [(36, .ptr 3 0)] [] [] (cF x) (cN x) (cN x).rs.length lf.S (limF site) [] []) = true := by
  cases x
  · exact ⟨_, wF0, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, wF1, by decide +kernel, by decide +kernel⟩

/-- The leaves after a row: the next row, or the `free` of the outer buffer, whose capacity is not `0`. -/
theorem next_walk (x : Bool) : ∃ lv, run code jt cuts (cN x).i (cN x).S = some lv ∧
    retsOk lv (cN x).ret = true ∧ (lv.all fun lf =>
    lf.conds.contains (.cmp .eq .W64 (.load 2 (vo x) 8) (.lit 0), true) ||
      lf.conds.contains (lastC, false) && headOk (cN x) x sigN lf ||
      lf.conds.contains (lastC, true) && lf.S.reg .rdi == some (.var 31) && writesWithin lf.S (limF site) &&
        bif x then lf.stop == .out "free" && lf.S.reg .rsp == some (.ptr 0 64) &&
          saved.all fun p => lf.S.reg p.1 == some (.var p.1.idx)
        else lf.stop == .call "free" cM.i && lf.S.reg .rsp == some (.ptr 0 0) &&
          callOk2 [] [] [] (cN x) cM cM.rs.length lf.S (limF site) [] []) = true := by
  cases x
  · exact ⟨_, wN0, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, wN1, by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.LayoutTables.DropFlushes
