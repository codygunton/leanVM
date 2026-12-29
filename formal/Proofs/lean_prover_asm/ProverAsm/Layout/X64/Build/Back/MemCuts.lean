module

public import ProverAsm.Layout.X64.Build.Back.BcCuts

/-!
# The memory's columns (S4's end and D4), 2126 to 2382 (x86-64): the cuts

The four windows' lengths are checked against the memory's; a memory below a block is filled cell by cell (2339 to
2381), a larger one by blocks: inline (2332 to 2335), or by the pool (2191 to 2336).

Ghosts: 264 the first page's address (0 with no page), 265 the cell's number, 266 and 267 the places of the cell and of
its count's power, 268 to 271 the windows' addresses, 272 to 275 the cell's four slots, 276 the blocks' number.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp

@[expose] public section

/-- The frame's words that the fill reads: the page's logarithm, the windows' addresses, the pair of the logarithm and
`g_powers`' `Vec`. -/
def wM : List Write :=
  [⟨0, 2176, 8, .lit 16⟩, ⟨0, 968, 8, .var 268⟩, ⟨0, 976, 8, .var 269⟩, ⟨0, 984, 8, .var 270⟩, ⟨0, 992, 8, .var 271⟩,
      ⟨0, 936, 8, .ptr 0 2176⟩,
    ⟨0, 944, 8, .ptr 0 1272⟩]

/-- The job's environment. -/
def wE4 : List Write := [⟨0, 1352, 8, .ptr 1 0⟩, ⟨0, 1360, 8, .ptr 0 2176⟩, ⟨0, 1368, 8, .ptr 0 936⟩,
    ⟨0, 1376, 8, .ptr 0 968⟩]

/-- The registers that the fill keeps: `q`'s words, `g_powers`' `Vec`, the windows. -/
def regsM : List (Reg64 × Sym) := [(.r12, .ptr rD 0), (.r13, .ptr 0 1272), (.r15, .ptr (rD + 3) 0)]

/-- **A small memory's pages** (2164): the pages' `Vec` has an entry, region 24. -/
def c2164 : Cut2 :=
  let C := cutK 2164 ((.rcx, .ptr 1 0) :: regsM) 0 wM
  toT { C with
    rs := C.rs ++ [(277, 8)], ro := C.ro ++ [24]
    aliases := C.aliases ++ [(.load 1 8 8, 24, 0)] }

/-- **A small memory** (`.LBB325_384`, 2341): RAX its first page. -/
def c2341 : Cut2 := toT (cutK 2341 ((.rax, .var 264) :: regsM) 0 wM)

/-- The cells' loop's registers. -/
def regsL4 : List (Reg64 × Sym) := (.rax, .var 264) :: (.r8, .var 265) :: (.r9, .label unwrittenCellLabel) :: regsM

/-- **The cells' loop's head** (`.LBB325_386`, 2348). -/
def c2348 : Cut2 := toT (cutK 2348 regsL4 0 wM)

/-- The places of the count's power and of the cell's slots. -/
def al4 : List (Sym × Nat × Int) :=
  [(.var 266, 24, 0), (.bin .add .W64 (.var 22) (.bin .mul .W64 (.load 24 24 4) (.lit 8)), 25, 0),
    (.bin .add .W64 (.var 268) (.bin .mul .W64 (.var 265) (.lit 8)), 26, 0),
    (.bin .add .W64 (.var 269) (.bin .mul .W64 (.var 265) (.lit 8)), 27, 0),
    (.bin .add .W64 (.var 270) (.bin .mul .W64 (.var 265) (.lit 8)), 28, 0),
    (.bin .add .W64 (.var 271) (.bin .mul .W64 (.var 265) (.lit 8)), 29, 0)]

/-- **A cell** (`.LBB325_389`, 2361): the cell, its count's power and its four slots are regions 24 to 29. -/
def c2361 : Cut2 :=
  let C := cutK 2361 ((.rdi, .var 266) :: (.r10, .ptr 0 1272) :: regsL4) 0 wM
  toT { C with
    rs := C.rs ++ [(266, 32), (267, 8), (272, 8), (273, 8), (274, 8), (275, 8)], ro := C.ro ++ [24, 25]
    aliases := C.aliases ++ al4 }

/-- **After a cell's writes** (2379). -/
def c2379 : Cut2 := toT (cutK 2379 regsL4 0 wM)

/-- **The publication's start** (2191): RBX the blocks' number. -/
def c2191 : Cut2 := toT (cutK 2191 [(.rbx, .var 276), (.r12, .ptr rD 0), (.r13, .ptr 0 1272)] 1 (wM ++ wE4))

/-- **The inline fill's start** (2331). -/
def c2331 : Cut2 := toT (cutK 2331 ((.rbx, .var 276) :: (.r14, inTaskS) :: regsM) 1 (wM ++ wE4) (ret := 2336))

/-- **After the blocks** (`.LBB325_382`, 2336). -/
def c2336 : Cut2 := cutK 2336 ((.r14, inTaskS) :: regsM) 1

/-- D4's cuts' directives. -/
def cuts4 : List Nat := [2164, 2191, 2331, 2336, 2341, 2348, 2361, 2379, 2382] ++ stopSites

/-- D4's writes: the frame, `IN_TASK`, the cell's slots. -/
def lim4 : List (Nat × Nat × Nat) := limF ++ [(26, 0, 8), (27, 0, 8), (28, 0, 8), (29, 0, 8)]

/-- D4's targets. -/
def tgt4 : Nat → Option Tgt
  | 2164 => some { e := { B := c2164 }, na := [(.load 1 8 8, 24, 0)] }
  | 2191 => some { e := { B := c2191 } }
  | 2331 => some { e := { B := c2331 } }
  | 2336 => some { e := { B := c2336, call := some ProverAsm.Contract.Layout.memoryImageTrampoline } }
  | 2341 => some { e := { B := c2341 } }
  | 2348 => some { e := { B := c2348 } }
  | 2361 => some { e := { B := c2361 }, na := al4 }
  | 2379 => some { e := { B := c2379 } }
  | 2382 => some { e := { B := c2382 } }
  | _ => none

/-- The four lengths' checks at 2126: a window is not as long as the memory. -/
def lenC (c : Nat) : SBool := .not <| .cmp .eq .W64 (.load 23 (16 * c + 8) 8) (.var 24)

/-- A memory of a block or more; a memory with no page. -/
def bigC : SBool := .not <| .cmp .ult .W64 (.var 24) (.lit 1024)
def noPage : SBool := .cmp .eq .W64 (.load 1 16 8) (.lit 0)

/-- The edge gives the windows' addresses. -/
def colsG (σ : List (Nat × Sym)) : Bool := (List.range 4).all fun c ↦ σ.lookup (268 + c) == some (.load 23 (16 * c) 8)

/-- Two threads or more; two blocks or more. -/
def fewB : SBool := .cmp .ult .W64 (.var 24) (.lit 2048)
def thr2 : SBool := .cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 2)

/-- From 2126: a stop needs a window that is not as long as the memory. -/
def chkM0 (lf : Leaf) : Bool :=
  (isStop lf && (List.range 4).any fun c ↦ lf.conds.contains (lenC c, true)) || ((List.range 4).all (fun c ↦
      lf.conds.contains (lenC c, false)) && writesWithin lf.S limF &&
    ((lf.stop == .at 2164 && lf.conds.contains (bigC, false) && lf.conds.contains (noPage, false) &&
      (pB (σB { B := c2164 } lf.S) [] c2126 c2164 == 24) &&
        (σB { B := c2164 } lf.S).all (fun q ↦ decide (264 ≤ q.1)) && colsG (σB { B := c2164 } lf.S) &&
        sameG (σB { B := c2164 } lf.S) 277) ||
      (lf.stop == .at 2341 && lf.conds.contains (bigC, false) && lf.conds.contains (noPage, true) &&
        (24 ≤ pB (σB { B := c2341 } lf.S) [] c2126 c2341) &&
        (σB { B := c2341 } lf.S).all (fun q ↦ decide (264 ≤ q.1)) && colsG (σB { B := c2341 } lf.S) &&
        (σB { B := c2341 } lf.S).lookup 264 == some (.lit 0)) ||
      (oldTo 264 c2126 tgt4 lf && lf.conds.contains (bigC, true) &&
        ((lf.stop == .at 2331 && colsG (σB { B := c2331 } lf.S) && (σB { B := c2331 } lf.S).lookup 276 == some
            (.bin .shr .W64 (.var 24) (.lit 10)))
          ||
          (lf.stop == .at 2191 && lf.conds.contains (fewB, false) && lf.conds.contains (thr2, false) && colsG
              (σB { B := c2191 } lf.S) &&
            (σB { B := c2191 } lf.S).lookup 276 == some (.bin .shr .W64 (.var 24) (.lit 10)))))))

/-- To the first page. -/
def chkM1 (lf : Leaf) : Bool :=
  oldTo 264 c2164 tgt4 lf && lf.stop == .at 2341 && (σB { B := c2341 } lf.S).lookup 264 == some (.load 24 0 8) &&
    (List.range 4).all fun c ↦ sameG (σB { B := c2341 } lf.S) (268 + c)

/-- The memory has no cell. -/
def noCell : SBool := .cmp .eq .W64 (.var 24) (.lit 0)

/-- To the loop, or to the end. -/
def chkM2 (lf : Leaf) : Bool :=
  oldTo 264 c2341 tgt4 lf && ((lf.stop == .at 2382 && lf.conds.contains (noCell, true)) ||
    (lf.stop == .at 2348 && lf.conds.contains (noCell, false) && (σB { B := c2348 } lf.S).lookup 265 == some (.lit 0) &&
      [264, 268, 269, 270, 271].all (sameG (σB { B := c2348 } lf.S))))

/-- The cell's number within its page. -/
def idx4 : Sym := .bin .bzhi .W64 (.var 265) (.bin .and .W32 (.un (.zext .W8) .W32 (.load 0 2176 1)) (.lit 63))

/-- No page at hand. -/
def zPage : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 264) (.var 264)) (.lit 0)

/-- The cell's place in its page is past the page's end; its count is past `g_powers`. -/
def offP : Sym := .bin .bzhi .W64 (.var 265) (.lit 16)
def pastP : SBool := .and (.not (.cmp .ult .W64 offP (.lit 65535))) (.not (.cmp .eq .W64 offP (.lit 65535)))
def overP : SBool := .or (.cmp .ult .W64 (.var 26) (.load 24 24 4)) (.cmp .eq .W64 (.var 26) (.load 24 24 4))

/-- To a cell, or an exit that the page's length excludes. -/
def chkM3 (lf : Leaf) : Bool :=
  lf.conds.contains (pastP, true) || (lf.stop == .at 2361 && writesWithin lf.S limF && (pB (σB { B := c2361 } lf.S) []
      c2348 c2361 == 24) &&
    (σB { B := c2361 } lf.S).all (fun q ↦ decide (264 ≤ q.1)) && [264, 265, 267, 268, 269, 270, 271, 272, 273, 274,
    275].all
      (sameG (σB { B := c2361 } lf.S)) &&
    ((lf.conds.contains (zPage, true) && (σB { B := c2361 } lf.S).lookup 266 == some (.label unwrittenCellLabel)) ||
      (lf.conds.contains (zPage, false) && (σB { B := c2361 } lf.S).lookup 266 ==
        some (.bin .add .W64 (.var 264) (.bin .shl .W64 (.bin .bzhi .W64 (.var 265) (.lit 16)) (.lit 5))))))

/-- A cell's writes, or an exit that the count's bound excludes. -/
def chkM4 (lf : Leaf) : Bool :=
  lf.conds.contains (overP, true) || (oldTo 264 c2361 tgt4 lf && lf.stop == .at 2379 && writesWithin lf.S lim4 &&
      [264, 265, 268, 269, 270,
      271].all
    (sameG (σB { B := c2379 } lf.S)) &&
    (List.range 4).all fun c ↦ (List.range 8).all fun i ↦ findWrite (26 + c) i lf.S.mem == some
      (if c = 3 then .load 25 0 8 else .load 24 (8 * c) 8, i))

/-- There is a next cell. -/
def nextC : SBool := .not <| .cmp .eq .W64 (.var 24) (.bin .add .W64 (.var 265) (.lit 1))

/-- To the next cell, or to the end. -/
def chkM5 (lf : Leaf) : Bool :=
  oldTo 264 c2379 tgt4 lf && ((lf.stop == .at 2382 && lf.conds.contains (nextC, false)) ||
    (lf.stop == .at 2348 && lf.conds.contains (nextC, true) && (σB { B := c2348 } lf.S).lookup 265 == some
    (.bin .add .W64 (.var 265) (.lit 1)) &&
      [264, 268, 269, 270, 271].all (sameG (σB { B := c2348 } lf.S))))

/-- To the inline call. -/
def chkM6 (lf : Leaf) : Bool :=
  lf.stop == .call ProverAsm.Contract.Layout.memoryImageTrampoline 2336 && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg
      .rdi == some (.ptr 0 1352) &&
    lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.var 276) && writesWithin lf.S [(0, 0, 8)] &&
    decide (c2336.rs.length ≤ pB (σB { B := c2336, call := some ProverAsm.Contract.Layout.memoryImageTrampoline } lf.S)
        [] c2331 c2336) &&
    (σB { B := c2336, call := some ProverAsm.Contract.Layout.memoryImageTrampoline } lf.S).all fun q ↦
    decide (264 ≤ q.1)

/-- To the end. -/
def chkM7 (lf : Leaf) : Bool := oldTo 264 c2336 tgt4 lf && lf.stop == .at 2382

end

end ProverAsm.Layout.X64.Build.Back
