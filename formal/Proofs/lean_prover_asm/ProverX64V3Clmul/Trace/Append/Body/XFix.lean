module

public import ProverX64V3Clmul.Trace.Append.Body.XTask
public import ProverX64V3Clmul.Trace.Append.Body.Ren
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XTask

/-!
# The end of the `XOR` table's dispatch: `IN_TASK` cleared, the chunks' lengths, the table's length (x86-64)

At `.LBB507_95` (blocks 119 to 125, `xEndSeg`, and `.LBB507_187`, blocks 221 and 222, `x187Seg`), `RowSet::append`
ends the `XOR` table's dispatch:

- it clears `IN_TASK` through its address at `F + 8` (`movb $0`);
- it reads the table's chunks' `Vec` (pointer `ptr`, `Cn` chunks) and its old length `start` in the `RowSet` at `F + 80`;
- from chunk `start / 2^14` on (`.LBB507_187` when that is not `0`), it sets each chunk's length to its rows, at most `2^14`
  (`xLen`): `.LBB507_98` for the first, the loop `.LBB507_100` for the others;
- at `.LBB507_101` it stores the table's new length `E` (the word at `F + 16`).

It reaches `XJEnd`, directive 44 of `xEndSeg`: `cmpq $0, 104(%rsp)`, the test before `dst`'s `free`. The frees are not here.
`.LBB507_95` (or `.LBB507_187`) loads R14 from the frame's word at `F + 88`, the parts' array `pp`; every cut from there carries it.

The walks run on what they read (`XCl`: the frame's words, the `RowSet`'s, `IN_TASK`'s and the chunks' entries' places), from a
memory `d0`; their memory invariant is `XLens`: `d0` but for `IN_TASK`, `0`, and the entries' lengths so far.

ONE PROOF FOR THREE TABLES. The `MUL` table's end (`.LBB507_203`, `mulEndSeg`, and `.LBB507_295`, `mul295Seg`) is this code
but for its header's offset in the `RowSet` (`32`) and its labels; the `SET` table's (`.LRowSetAppend_311`, `setEndSeg`, and
`.LRowSetAppend_403`, `set403Seg`) also but for its header (`64`), its labels and one directive: no `.align 16, 144` before the
loop's head, so its named directives (`FixCuts`: the first chunk's length, the loop's head, the table's length, the test before
`dst`'s `free`) are `setFC` (`16`, `33`, `41`, `43`), not `xFC` (`16`, `34`, `42`, `44`). The proofs (`xf_*G`, `xf_runG`) take
the directives `fc`, the code as `XFixCode fc` (the walks at the code are the `XOR` walks with their labels moved and their
directives moved by `fc.map`) and what the end reads as `XClG` (the header `H` above the `RowSet`); `xFixCode`, `mulFixCode`
and `setFixCode` are the three tables' code, `xf_*`, `mf_run` and `sf_run` the instances. `XJ98`, `XJ100`, `XJ101` and `XJEndG`
are the states at `xFC` (`XJ98C xFC`, …).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The dispatch's end, blocks 119 (`.LBB507_95`) to 125 (`.LBB507_101`). -/
def xEndSeg : List Directive := b119 ++ (b120 ++ (b121 ++ (b122 ++ (b123 ++ (b124 ++ b125)))))

theorem xEndSeg_in_code : xEndSeg.IsInfixAt code b119Offset := by
  have h124 := isInfixAt_append_of' b124_in_code b124_next b125_in_code
  have h123 := isInfixAt_append_of' b123_in_code b123_next h124
  have h122 := isInfixAt_append_of' b122_in_code b122_next h123
  have h121 := isInfixAt_append_of' b121_in_code b121_next h122
  have h120 := isInfixAt_append_of' b120_in_code b120_next h121
  exact isInfixAt_append_of' b119_in_code b119_next h120

theorem xEndSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xEndSeg (K + b119Offset) :=
  Placed.infix hp xEndSeg_in_code (append_ne_nil (ne_nil_of_length b119_length (by decide)))

/-- `.LBB507_187`, blocks 221 and 222: the first chunk to set is not chunk `0`. -/
def x187Seg : List Directive := b221 ++ b222

theorem x187Seg_in_code : x187Seg.IsInfixAt code b221Offset :=
  isInfixAt_append_of' b221_in_code b221_next b222_in_code

theorem x187Seg_placed [Host] {K : Nat} (hp : Placed code K) : Placed x187Seg (K + b221Offset) :=
  Placed.infix hp x187Seg_in_code (append_ne_nil (ne_nil_of_length b221_length (by decide)))

/-- The cuts: the first chunk to set (`.LBB507_98`), the next ones (`.LBB507_100`), the table's length (`.LBB507_101`). -/
def xECuts : List Nat := [16, 34, 42]

/-- At `.LBB507_95`: region 0 the frame from the return slot, region 1 `IN_TASK` (at `F + 8`), region 2 the `XOR` table's
`Rows` in the `RowSet` (at `F + 80`); 0 and 2 read-only. -/
def x95S : SState := initRo [0, 2] [176, 1, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0), (.load 0 88 8, 2, 0)]

/-- At `.LBB507_98`: region 0 the first chunk's length word, its entry in R8. -/
def x98S : SState := init [8] [(.r8, .ptr 0 (-16))]

/-- At `.LBB507_100`: region 0 the chunk's length word, its entry in RSI. -/
def x100S : SState := init [8] [(.rsi, .ptr 0 (-16))]

/-- At `.LBB507_101`: region 0 the table's length word, the `RowSet` in RBX. -/
def x101S : SState := init [8] [(.rbx, .ptr 0 (-24))]

/-- At `.LBB507_187`: region 0 the frame. -/
def x187S : SState := initRo [0] [176] [(.rsp, .ptr 0 8)]

/-- Chunk `c`'s rows of `E`: at most `2^14`. -/
def xLen (E c : Nat) : Nat := min 16384 (E - 16384 * c)

end

set_option Elab.async false

sym_walk wXe95 := run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S
sym_walk wXe98 := run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S
sym_walk wXe100 := run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S
sym_walk wXe101 := run xEndSeg (jumpTable xEndSeg) [44] 42 x101S
sym_walk wXe187 := run x187Seg (jumpTable x187Seg) [] 0 x187S

/-! ## The same code for another table

The `MUL` table's end (`.LBB507_203`, blocks 250 to 256, and `.LBB507_295`, blocks 352 and 353) is this code instruction for
instruction but for the `RowSet`'s words it reads and writes (`40(%rbx)`, `48(%rbx)`, `56(%rbx)`: its header at `H = 32`) and its
labels. With region 2 based at the table's header (`x95SH H`, the `RowSet` `H` below it) its walks from `.LBB507_95`'s, `_98`'s,
`_100`'s and `_187`'s places are the `XOR` walks with their labels moved; from `.LBB507_101`'s, RBX is `H + 24` below the length
word (`x101SH H`), and its leaf is the one write (`x101LS H`). `XFixCode seg seg' f H` says this of the segments `seg`, `seg'`;
the proofs below take it. The `MUL` table's walks are run here, from its own code. -/

@[expose] public section

/-- `.LBB507_95`'s start for a table whose header is `H` above the `RowSet` (region 2). -/
def x95SH (H : Nat) : SState :=
  initRo [0, 2] [176, 1, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0), (.load 0 88 8, 2, -((H : Nat) : Int))]

/-- `.LBB507_101`'s start: RBX the `RowSet`, `H + 24` below the table's length word (region 0). -/
def x101SH (H : Nat) : SState := init [8] [(.rbx, .ptr 0 (-((H + 24 : Nat) : Int)))]

/-- `.LBB507_101`'s leaf: the length word written from R10. -/
def x101LS (H : Nat) : SState := { x101SH H with mem := [⟨0, 0, 8, .reg .r10⟩] }

/-- A leaf with its stop's label moved by `f` and the aliases of the state `S0` (where a walk's start says how its regions sit,
which no proof reads). -/
def Leaf.adapt (f : Label → Label) (S0 : SState) (lf : Leaf) : Leaf :=
  { lf with stop := stopRelabel f lf.stop, S := { lf.S with aliases := S0.aliases } }

/-- **The dispatch's end's named directives** in its segment: the first chunk's length (`.LBB507_98`), the loop's head
(`.LBB507_100`), the table's length (`.LBB507_101`) and the test before `dst`'s `free` (`cmpq $0, 104(%rsp)`); the renaming that its registers are
read through (`RegRen`), and whether it loads R14 from the frame's word at `F + 88` (`pl`; the `KECCAK` table's does not). -/
structure FixCuts where
  i98 : Nat
  i100 : Nat
  i101 : Nat
  iEnd : Nat
  ρ : RegRen := .id
  pl : Bool := true

/-- The `XOR` and `MUL` tables' directives (`xEndSeg`, `mulEndSeg`: an `.align 16, 144` before the loop's head). -/
def xFC : FixCuts := { i98 := 16, i100 := 34, i101 := 42, iEnd := 44 }

/-- The walks' cuts at `fc`. -/
def FixCuts.cuts (fc : FixCuts) : List Nat := [fc.i98, fc.i100, fc.i101]

/-- The `XOR` table's directives (`xFC`) moved to `fc`'s. -/
def FixCuts.map (fc : FixCuts) (i : Nat) : Nat :=
  if i = 16 then fc.i98 else if i = 34 then fc.i100 else if i = 42 then fc.i101 else if i = 44 then fc.iEnd else i

/-- **The dispatch's end's code at `seg` (and `seg'` for `.LBB507_187`)**, its directives `fc`, for a table whose header is `H`
above the `RowSet`: its walks are the `XOR` table's with their labels out moved by `f` and their directives by `fc.map` (and
`.LBB507_95`'s leaves with its start's aliases), but `.LBB507_101`'s, the one write; its cuts are labelled. -/
structure XFixCode (fc : FixCuts) (seg seg' : List Directive) (f : Label → Label) (H : Nat) : Prop where
  w95 : run seg (jumpTable seg) fc.cuts 0 (x95SH H) =
    (run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S).map (List.map fun lf ↦ leafAt fc.map (Leaf.adapt f (x95SH H) lf))
  w98 : run seg (jumpTable seg) fc.cuts fc.i98 x98S =
    (run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S).map (List.map fun lf ↦ leafAt fc.map (Leaf.relabel f lf))
  w100 : run seg (jumpTable seg) fc.cuts fc.i100 x100S =
    (run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S).map (List.map fun lf ↦ leafAt fc.map (Leaf.relabel f lf))
  w101 : run seg (jumpTable seg) [fc.iEnd] fc.i101 (x101SH H) = some [{ conds := [], S := x101LS H, stop := .at fc.iEnd }]
  w187 : run seg' (jumpTable seg') [] 0 x187S =
    (run x187Seg (jumpTable x187Seg) [] 0 x187S).map (List.map fun lf ↦ leafAt fc.map (Leaf.relabel f lf))
  l98 : seg[fc.i98]? = some (.label (f ".LRowSetAppend_98"))
  l101 : seg[fc.i101]? = some (.label (f ".LRowSetAppend_101"))
  l187 : seg'[0]? = some (.label (f ".LRowSetAppend_187"))

/-- What a leaf that loads R14 holds there, in code that does not load it (`b` false): its value at the start. -/
def r14Of (b : Bool) : Option NativeRustcX64.Sym → Option NativeRustcX64.Sym
  | some (.reg r) => some (.reg r)
  | s => if b then s else some (.reg .r14)

/-- The leaf `lf` with R14 as `r14Of` says. -/
def Leaf.r14 (b : Bool) (lf : Leaf) : Leaf :=
  { lf with S := { lf.S with regs := lf.S.regs.set 14 (r14Of b (lf.S.reg .r14)) } }

/-- **What the proof of a dispatch's end takes of its code** (`XFixCode`), its registers read through `fc.ρ`: the walks are the
`XOR` table's, R14 loaded only if `fc.pl`. `XFixCode.as` gives it for no renaming. -/
structure XFixAs [Host] (fc : FixCuts) (seg seg' : List Directive) (f : Label → Label) (H : Nat) : Prop where
  w95 : WalkAs fc.ρ fc.ρ seg 0 (x95SH H) (((run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S).getD []).map
    fun lf ↦ Leaf.r14 fc.pl (leafAt fc.map (Leaf.adapt f (x95SH H) lf)))
  w98 : WalkAs fc.ρ fc.ρ seg fc.i98 x98S (((run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S).getD []).map
    fun lf ↦ leafAt fc.map (Leaf.relabel f lf))
  w100 : WalkAs fc.ρ fc.ρ seg fc.i100 x100S (((run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S).getD []).map
    fun lf ↦ leafAt fc.map (Leaf.relabel f lf))
  w101 : WalkAs fc.ρ fc.ρ seg fc.i101 (x101SH H) [{ conds := [], S := x101LS H, stop := .at fc.iEnd }]
  w187 : WalkAs fc.ρ fc.ρ seg' 0 x187S (((run x187Seg (jumpTable x187Seg) [] 0 x187S).getD []).map
    fun lf ↦ Leaf.r14 fc.pl (leafAt fc.map (Leaf.relabel f lf)))
  l98 : seg[fc.i98]? = some (.label (f ".LRowSetAppend_98"))
  l101 : seg[fc.i101]? = some (.label (f ".LRowSetAppend_101"))
  l187 : seg'[0]? = some (.label (f ".LRowSetAppend_187"))

/-- `XFixCode` for a code with no register renamed that loads R14. -/
theorem XFixCode.as [Host] {fc : FixCuts} {seg seg' : List Directive} {f : Label → Label} {H : Nat}
    (h : XFixCode fc seg seg' f H) (hρ : fc.ρ = .id) (hb : fc.pl = true) : XFixAs fc seg seg' f H := by
  have h95 := h.w95
  have h98 := h.w98
  have h100 := h.w100
  have h187 := h.w187
  rw [wXe95] at h95
  rw [wXe98] at h98
  rw [wXe100] at h100
  rw [wXe187] at h187
  refine ⟨?_, ?_, ?_, ?_, ?_, h.l98, h.l101, h.l187⟩ <;> rw [hρ] <;> (try rw [hb])
  · rw [wXe95]
    refine WalksAs.only (WalkAs.of_run h95) ?_
    simp only [Option.getD, List.map, OnlyOf]
    exact ⟨⟨trivial, allRegs, true, rfl⟩, ⟨trivial, allRegs, true, rfl⟩, ⟨trivial, allRegs, true, rfl⟩, trivial⟩
  · rw [wXe98]
    exact WalkAs.of_run h98
  · rw [wXe100]
    exact WalkAs.of_run h100
  · exact WalkAs.of_run h.w101
  · rw [wXe187]
    refine WalksAs.only (WalkAs.of_run h187) ?_
    simp only [Option.getD, List.map, OnlyOf]
    exact ⟨⟨trivial, allRegs, true, rfl⟩, ⟨trivial, allRegs, true, rfl⟩, trivial⟩

theorem relabel_id : Leaf.relabel id = id := by
  funext lf
  cases lf with
  | mk c S st => cases st <;> rfl

/-- The `XOR` table's end is its own code. -/
theorem xFixCode : XFixCode xFC xEndSeg x187Seg id 0 :=
  ⟨by show run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S = _; rw [wXe95]; rfl,
    by show run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S = _; rw [wXe98]; rfl,
    by show run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S = _; rw [wXe100]; rfl,
    wXe101.trans rfl, by rw [wXe187]; rfl, rfl, rfl, rfl⟩

/-- The `MUL` table's end, blocks 250 (`.LBB507_203`) to 256 (`.LBB507_209`). -/
def mulEndSeg : List Directive := b250 ++ (b251 ++ (b252 ++ (b253 ++ (b254 ++ (b255 ++ b256)))))

theorem mulEndSeg_in_code : mulEndSeg.IsInfixAt code b250Offset := by
  have h255 := isInfixAt_append_of' b255_in_code b255_next b256_in_code
  have h254 := isInfixAt_append_of' b254_in_code b254_next h255
  have h253 := isInfixAt_append_of' b253_in_code b253_next h254
  have h252 := isInfixAt_append_of' b252_in_code b252_next h253
  have h251 := isInfixAt_append_of' b251_in_code b251_next h252
  exact isInfixAt_append_of' b250_in_code b250_next h251

theorem mulEndSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulEndSeg (K + b250Offset) :=
  Placed.infix hp mulEndSeg_in_code (append_ne_nil (ne_nil_of_length b250_length (by decide)))

/-- `.LBB507_295`, blocks 352 and 353: the `MUL` table's `.LBB507_187`. -/
def mul295Seg : List Directive := b352 ++ b353

theorem mul295Seg_in_code : mul295Seg.IsInfixAt code b352Offset :=
  isInfixAt_append_of' b352_in_code b352_next b353_in_code

theorem mul295Seg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mul295Seg (K + b352Offset) :=
  Placed.infix hp mul295Seg_in_code (append_ne_nil (ne_nil_of_length b352_length (by decide)))

/-- The `MUL` table's labels for the `XOR` table's, in the dispatch's end. -/
def mulFixRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_187" then ".LRowSetAppend_295"
  else if l = ".LRowSetAppend_98" then ".LRowSetAppend_206"
  else if l = ".LRowSetAppend_101" then ".LRowSetAppend_209"
  else l

end

sym_walk wMe95 := run mulEndSeg (jumpTable mulEndSeg) xECuts 0 (x95SH 32)
sym_walk wMe98 := run mulEndSeg (jumpTable mulEndSeg) xECuts 16 x98S
sym_walk wMe100 := run mulEndSeg (jumpTable mulEndSeg) xECuts 34 x100S
sym_walk wMe101 := run mulEndSeg (jumpTable mulEndSeg) [44] 42 (x101SH 32)
sym_walk wMe187 := run mul295Seg (jumpTable mul295Seg) [] 0 x187S

public section

/-- **The `MUL` table's end is the `XOR` table's code**, its header `32` above the `RowSet`, its labels moved by
`mulFixRelabel`. -/
theorem mulFixCode : XFixCode xFC mulEndSeg mul295Seg mulFixRelabel 32 := by
  refine ⟨wMe95.trans ?_, wMe98.trans ?_, wMe100.trans ?_, wMe101.trans rfl, wMe187.trans ?_, ?_, ?_, ?_⟩
  · rw [wXe95]; simp [Leaf.adapt, stopRelabel, mulFixRelabel]; exact ⟨rfl, rfl, rfl⟩
  · rw [wXe98]; simp [Leaf.relabel, stopRelabel]; exact ⟨rfl, rfl⟩
  · rw [wXe100]; simp [Leaf.relabel, stopRelabel]; exact ⟨rfl, rfl⟩
  · rw [wXe187]; simp [Leaf.relabel, stopRelabel, mulFixRelabel]; exact ⟨rfl, rfl⟩
  · simp [mulFixRelabel]; rfl
  · simp [mulFixRelabel]; rfl
  · simp [mulFixRelabel]; rfl

end

@[expose] public section

/-- The `SET` table's end, blocks 381 (`.LRowSetAppend_311`) to 387 (`.LRowSetAppend_317`). -/
def setEndSeg : List Directive := b381 ++ (b382 ++ (b383 ++ (b384 ++ (b385 ++ (b386 ++ b387)))))

theorem setEndSeg_in_code : setEndSeg.IsInfixAt code b381Offset := by
  have h386 := isInfixAt_append_of' b386_in_code b386_next b387_in_code
  have h385 := isInfixAt_append_of' b385_in_code b385_next h386
  have h384 := isInfixAt_append_of' b384_in_code b384_next h385
  have h383 := isInfixAt_append_of' b383_in_code b383_next h384
  have h382 := isInfixAt_append_of' b382_in_code b382_next h383
  exact isInfixAt_append_of' b381_in_code b381_next h382

theorem setEndSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed setEndSeg (K + b381Offset) :=
  Placed.infix hp setEndSeg_in_code (append_ne_nil (ne_nil_of_length b381_length (by decide)))

/-- `.LRowSetAppend_403`, blocks 482 and 483: the `SET` table's `.LBB507_187`. -/
def set403Seg : List Directive := b482 ++ b483

theorem set403Seg_in_code : set403Seg.IsInfixAt code b482Offset :=
  isInfixAt_append_of' b482_in_code b482_next b483_in_code

theorem set403Seg_placed [Host] {K : Nat} (hp : Placed code K) : Placed set403Seg (K + b482Offset) :=
  Placed.infix hp set403Seg_in_code (append_ne_nil (ne_nil_of_length b482_length (by decide)))

/-- The `SET` table's end's named directives: no `.align` before the loop's head. -/
def setFC : FixCuts := { i98 := 16, i100 := 33, i101 := 41, iEnd := 43 }

/-- The `SET` table's labels for the `XOR` table's, in the dispatch's end. -/
def setFixRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_187" then ".LRowSetAppend_403"
  else if l = ".LRowSetAppend_98" then ".LRowSetAppend_314"
  else if l = ".LRowSetAppend_101" then ".LRowSetAppend_317"
  else l

end

sym_walk wSe95 := run setEndSeg (jumpTable setEndSeg) setFC.cuts 0 (x95SH 64)
sym_walk wSe98 := run setEndSeg (jumpTable setEndSeg) setFC.cuts 16 x98S
sym_walk wSe100 := run setEndSeg (jumpTable setEndSeg) setFC.cuts 33 x100S
sym_walk wSe101 := run setEndSeg (jumpTable setEndSeg) [43] 41 (x101SH 64)
sym_walk wSe403 := run set403Seg (jumpTable set403Seg) [] 0 x187S

public section

/-- **The `SET` table's end is the `XOR` table's code**, its header `64` above the `RowSet`, its labels moved by `setFixRelabel`,
its directives by `setFC.map`. -/
theorem setFixCode : XFixCode setFC setEndSeg set403Seg setFixRelabel 64 := by
  refine ⟨wSe95.trans ?_, wSe98.trans ?_, wSe100.trans ?_, wSe101.trans rfl, wSe403.trans ?_, ?_, ?_, ?_⟩
  · rw [wXe95]; simp [Leaf.adapt, stopRelabel, setFixRelabel, leafAt, stopTo, FixCuts.map, setFC]; exact ⟨rfl, rfl, rfl⟩
  · rw [wXe98]; simp [Leaf.relabel, stopRelabel, leafAt, stopTo, FixCuts.map, setFC]; exact ⟨rfl, rfl⟩
  · rw [wXe100]; simp [Leaf.relabel, stopRelabel, leafAt, stopTo, FixCuts.map, setFC]; rfl
  · rw [wXe187]; simp [Leaf.relabel, stopRelabel, setFixRelabel, leafAt, stopTo]; exact ⟨rfl, rfl⟩
  · simp [setFixRelabel, setFC]; rfl
  · simp [setFixRelabel, setFC]; rfl
  · simp [setFixRelabel]; rfl

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the dispatch's end reads**, in memory `d`: the frame's words (`IN_TASK`'s address `it` at `F + 8`, the `RowSet` `sf` at
`F + 80`, the new length `E` at `F + 16`); the `XOR` table's chunks' `Vec`'s pointer `ptr` and length `Cn` and its old length
`start`; the frame, the `RowSet`'s 32 bytes, `IN_TASK` and the chunks' length words data memory that does not wrap around;
`IN_TASK` apart from the frame, the `RowSet` and the length words, the table's length apart from the length words; `Cn` the chunks
`E` rows fill. -/
structure XCl (F sf ptr it : BitVec 64) (E start Cn : Nat) (d : DataMem) : Prop where
  fIt : WordAt d (slot F 8) 8 it.toNat
  fSf : WordAt d (slot F 80) 8 sf.toNat
  fE : WordAt d (slot F 16) 8 E
  hPtr : WordAt d (sf + 8#64) 8 ptr.toNat
  hCn : WordAt d (sf + 16#64) 8 Cn
  hLen : WordAt d (sf + BitVec.ofNat 64 24) 8 start
  frameM : Mapped d (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  hdrM : Mapped d sf 32
  hdrNw : NoWrap sf 32
  itM : Mapped d it 1
  itNw : NoWrap it 1
  itFrame : Apart it 1 (F - 8#64) 176
  itHdr : Apart it 1 sf 32
  entM : ∀ c < Cn, Mapped d (centry ptr c + 16#64) 8
  entNw : ptr.toNat + 24 * Cn < 2 ^ 64
  itEnt : ∀ c < Cn, Apart it 1 (centry ptr c + 16#64) 8
  lenEnt : ∀ c < Cn, Apart (sf + BitVec.ofNat 64 24) 8 (centry ptr c + 16#64) 8
  cn : Cn = chunksOf E
  eLt : E < 2 ^ 62
  start : start ≤ E

/-- **What the dispatch's end reads**, for a table whose header `hb` is `H` above the `RowSet` `rs` (the word at `F + 80`): as
`XCl`, the table's words at `hb`. -/
structure XClG (F rs hb ptr it : BitVec 64) (H E start Cn : Nat) (d : DataMem) : Prop where
  fIt : WordAt d (slot F 8) 8 it.toNat
  fSf : WordAt d (slot F 80) 8 rs.toNat
  fE : WordAt d (slot F 16) 8 E
  hPtr : WordAt d (hb + 8#64) 8 ptr.toNat
  hCn : WordAt d (hb + 16#64) 8 Cn
  hLen : WordAt d (hb + BitVec.ofNat 64 24) 8 start
  frameM : Mapped d (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  hdrM : Mapped d hb 32
  hdrNw : NoWrap hb 32
  itM : Mapped d it 1
  itNw : NoWrap it 1
  itFrame : Apart it 1 (F - 8#64) 176
  itHdr : Apart it 1 hb 32
  entM : ∀ c < Cn, Mapped d (centry ptr c + 16#64) 8
  entNw : ptr.toNat + 24 * Cn < 2 ^ 64
  itEnt : ∀ c < Cn, Apart it 1 (centry ptr c + 16#64) 8
  lenEnt : ∀ c < Cn, Apart (hb + BitVec.ofNat 64 24) 8 (centry ptr c + 16#64) 8
  cn : Cn = chunksOf E
  eLt : E < 2 ^ 62
  start : start ≤ E
  hbE : hb = rs + BitVec.ofNat 64 H

omit [Kraken.Labels] in
/-- The `XOR` table's (`XCl`), its header the `RowSet`. -/
theorem XCl.toG {F sf ptr it : BitVec 64} {E start Cn : Nat} {d : DataMem} (h : XCl F sf ptr it E start Cn d) :
    XClG F sf sf ptr it 0 E start Cn d :=
  ⟨h.fIt, h.fSf, h.fE, h.hPtr, h.hCn, h.hLen, h.frameM, h.frameNw, h.hdrM, h.hdrNw, h.itM, h.itNw, h.itFrame, h.itHdr,
    h.entM, h.entNw, h.itEnt, h.lenEnt, h.cn, h.eLt, h.start, (add_ofNat_zero _).symm⟩

end

/-- **The dispatch's end's memory**, from `d0`: `IN_TASK` `0`, the length words of chunks `c0` to `c` set (`xLen`), every other
byte as in `d0`, data memory kept. -/
structure XLens (it ptr : BitVec 64) (E c0 c : Nat) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d (fun q ↦ InRange it 1 q ∨ ∃ c', c0 ≤ c' ∧ c' < c ∧ InRange (centry ptr c' + 16#64) 8 q)
  it : WordAt d it 1 0
  lens : ∀ c', c0 ≤ c' → c' < c → WordAt d (centry ptr c' + 16#64) 8 (xLen E c')

section
variable [Host]

/-- **The first chunk to set** (`.LBB507_98`, the segment at `k`), `c0 = start / 2^14`. -/
def XJ98C (fc : FixCuts) (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + fc.i98) ∧ start / 16384 < Cn ∧ reg (fc.ρ.view st.data) .rsp = F ∧ st.data.df = false ∧
    reg (fc.ρ.view st.data) .rcx = ptr ∧ reg (fc.ρ.view st.data) .rdx = BitVec.ofNat 64 Cn ∧ reg (fc.ρ.view st.data) .r8 = centry ptr (start / 16384) ∧
    reg (fc.ρ.view st.data) .rdi = BitVec.ofNat 64 (16384 * (start / 16384)) ∧ reg (fc.ρ.view st.data) .rax = BitVec.ofNat 64 (start / 16384) ∧
    reg (fc.ρ.view st.data) .r10 = BitVec.ofNat 64 E ∧ reg (fc.ρ.view st.data) .rbx = sf ∧
    XLens it ptr E (start / 16384) (start / 16384) d0 st.data.dmem) ∧ reg (fc.ρ.view st.data) .r14 = pp

/-- **Chunk `c`** (`.LBB507_100`), after the first: RSI its entry, RAX and RDI its rows from its first on, RCX the entries' end. -/
def XJ100C (fc : FixCuts) (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (c : Nat)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + fc.i100) ∧ start / 16384 < c ∧ c < Cn ∧ reg (fc.ρ.view st.data) .rsp = F ∧ st.data.df = false ∧
    reg (fc.ρ.view st.data) .rcx = centry ptr Cn ∧ reg (fc.ρ.view st.data) .rdx = BitVec.ofNat 64 16384 ∧ reg (fc.ρ.view st.data) .rsi = centry ptr c ∧
    reg (fc.ρ.view st.data) .rax = BitVec.ofNat 64 (E - 16384 * c) ∧ reg (fc.ρ.view st.data) .rdi = BitVec.ofNat 64 (E - 16384 * c) ∧
    reg (fc.ρ.view st.data) .r10 = BitVec.ofNat 64 E ∧ reg (fc.ρ.view st.data) .rbx = sf ∧ XLens it ptr E (start / 16384) c d0 st.data.dmem) ∧
    reg (fc.ρ.view st.data) .r14 = pp

/-- **The table's length** (`.LBB507_101`): every chunk's length set. -/
def XJ101C (fc : FixCuts) (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + fc.i101) ∧ reg (fc.ρ.view st.data) .rsp = F ∧ st.data.df = false ∧ reg (fc.ρ.view st.data) .r10 = BitVec.ofNat 64 E ∧
    reg (fc.ρ.view st.data) .rbx = sf ∧ XLens it ptr E (start / 16384) Cn d0 st.data.dmem) ∧ reg (fc.ρ.view st.data) .r14 = pp

/-- **The dispatch's end done** (directive 44, `cmpq $0, 104(%rsp)`, before `dst`'s `free`): RSP `F`, the direction flag clear,
RBX the `RowSet`; from `d0`, `IN_TASK` `0`, every chunk from `start / 2^14` on its length (`xLen`), the table's length `E`, and
every other byte as before. -/
def XJEnd (k : Nat) (F sf ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 44) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧ reg st.data .rbx = sf ∧
    Kept d0 st.data.dmem ∧
    SameOutside d0 st.data.dmem (fun q ↦ InRange it 1 q ∨ InRange (sf + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, start / 16384 ≤ c ∧ c < Cn ∧ InRange (centry ptr c + 16#64) 8 q) ∧
    WordAt st.data.dmem it 1 0 ∧ WordAt st.data.dmem (sf + BitVec.ofNat 64 24) 8 E ∧
    ∀ c, start / 16384 ≤ c → c < Cn → WordAt st.data.dmem (centry ptr c + 16#64) 8 (xLen E c)) ∧
    reg st.data .r14 = pp

/-- **The dispatch's end done**, for a table whose header `hb` is above the `RowSet` `rs`: as `XJEnd`, RBX `rs`, the length word
at `hb + 24`. -/
def XJEndGC (fc : FixCuts) (k : Nat) (F rs hb ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + fc.iEnd) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧ reg st.data .rbx = rs ∧
    Kept d0 st.data.dmem ∧
    SameOutside d0 st.data.dmem (fun q ↦ InRange it 1 q ∨ InRange (hb + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, start / 16384 ≤ c ∧ c < Cn ∧ InRange (centry ptr c + 16#64) 8 q) ∧
    WordAt st.data.dmem it 1 0 ∧ WordAt st.data.dmem (hb + BitVec.ofNat 64 24) 8 E ∧
    ∀ c, start / 16384 ≤ c → c < Cn → WordAt st.data.dmem (centry ptr c + 16#64) 8 (xLen E c)) ∧
    reg st.data .r14 = pp

/-- `XJEndGC`, the registers read through `fc.ρ`. -/
def XJEndR (fc : FixCuts) (k : Nat) (F rs hb ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + fc.iEnd) ∧ reg (fc.ρ.view st.data) .rsp = F ∧ st.data.df = false ∧ reg (fc.ρ.view st.data) .rbx = rs ∧
    Kept d0 st.data.dmem ∧
    SameOutside d0 st.data.dmem (fun q ↦ InRange it 1 q ∨ InRange (hb + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, start / 16384 ≤ c ∧ c < Cn ∧ InRange (centry ptr c + 16#64) 8 q) ∧
    WordAt st.data.dmem it 1 0 ∧ WordAt st.data.dmem (hb + BitVec.ofNat 64 24) 8 E ∧
    ∀ c, start / 16384 ≤ c → c < Cn → WordAt st.data.dmem (centry ptr c + 16#64) 8 (xLen E c)) ∧
    reg (fc.ρ.view st.data) .r14 = pp

/-- **What R14 will hold** at the dispatch's end: the frame's word at `F + 88`, if the code loads it, else its value now. -/
def PpAt (fc : FixCuts) (F pp : BitVec 64) (d0 : DataMem) (m : MachineData) : Prop :=
  if fc.pl then WordAt d0 (slot F 88) 8 pp.toNat else reg (fc.ρ.view m) .r14 = pp

/-- `XJEndGC` at the `XOR` and `MUL` tables' directives (directive 44). -/
abbrev XJEndG (k : Nat) (F rs hb ptr it : BitVec 64) (E start Cn : Nat) (d0 : DataMem) (pp : BitVec 64) (st : MachineState) :
    Prop :=
  XJEndGC xFC k F rs hb ptr it E start Cn d0 pp st

end

end

public section

/-! ## Arithmetic -/

theorem xsub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem xofNat_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem add16_neg16 (x : BitVec 64) : x + 16#64 + BitVec.ofInt 64 (-16) = x := by
  rw [BitVec.add_assoc, show 16#64 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]

theorem add24_neg24 (x : BitVec 64) : x + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]

theorem centry_next (ptr : BitVec 64) (c : Nat) : centry ptr c + 16#64 + BitVec.ofInt 64 8 = centry ptr (c + 1) := by
  unfold centry
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    add_ofNat_add_ofNat, add_ofNat_add_ofNat, show 24 * c + 16 + 8 = 24 * (c + 1) by omega]

theorem centry_toNat {ptr : BitVec 64} {c : Nat} (h : ptr.toNat + 24 * c < 2 ^ 64) :
    (centry ptr c).toNat = ptr.toNat + 24 * c := toNat_add_ofNat _ _ h

theorem centry_len_toNat {ptr : BitVec 64} {c : Nat} (h : ptr.toNat + 24 * c + 24 < 2 ^ 64) :
    (centry ptr c + 16#64).toNat = ptr.toNat + 24 * c + 16 := by
  unfold centry
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The written length: `2^14` or the rows left. -/
theorem xLen_eval {E c : Nat} (hc : 16384 * c < E) (hE : E < 2 ^ 64) :
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 E - BitVec.ofNat 64 (16384 * c)) (BitVec.ofNat 64 16384)) = true then
      BitVec.ofNat 64 16384 else BitVec.ofNat 64 E - BitVec.ofNat 64 (16384 * c)) = BitVec.ofNat 64 (xLen E c) := by
  rw [xofNat_sub (by omega) hE, ult_apply (by omega) (by decide)]
  unfold xLen
  split
  · next hh =>
    have : ¬ E - 16384 * c < 16384 := by simpa using hh
    congr 1
    omega
  · next hh =>
    have : E - 16384 * c < 16384 := by simpa using hh
    congr 1
    omega

theorem xLen_lt (E c : Nat) : xLen E c < 2 ^ 64 := by
  unfold xLen
  omega

/-- `x &&& (2^64 - 2^14)`: `x` down to a multiple of `2^14`. -/
theorem and_mask14 {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709535232 = 16384 * (x / 16384) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709535232 : Nat) = (2 ^ 50 - 1) * 2 ^ 14 by decide, show 16384 * (x / 16384) =
    (x / 2 ^ 14) * 2 ^ 14 by rw [Nat.mul_comm]; rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : 14 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    by_cases h64 : i < 64
    · simp [h, show i - 14 < 50 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
        (by omega)))
      simp [this]
  · simp [h]

/-! ## The memory -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem frame_byte {F : BitVec 64} {o i : Nat} (h : o + 8 + i < 176) :
    InRange (F - 8#64) 176 (slot F o + BitVec.ofNat 64 i) := by
  rw [← slot_eq, add_ofNat_add_ofNat]
  exact inRange_off0 h (by decide)

omit [Kraken.Labels] in
theorem inRange_apart {a b q : BitVec 64} {n n' : Nat} (hap : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h : InRange a n q) : ¬ InRange b n' q := fun h' ↦ by
  unfold Apart at hap
  unfold NoWrap at ha hb
  rw [Sym.inRange_iff ha] at h
  rw [Sym.inRange_iff hb] at h'
  omega

omit [Kraken.Labels] in
theorem XClG.entNw' {F rs hb ptr it : BitVec 64} {H E start Cn : Nat} {d : DataMem} (h : XClG F rs hb ptr it H E start Cn d)
    {c : Nat}
    (hc : c < Cn) : NoWrap (centry ptr c + 16#64) 8 := by
  have := h.entNw
  unfold NoWrap
  rw [centry_len_toNat (by omega)]
  omega

omit [Kraken.Labels] in
/-- Two chunks' length words are apart. -/
theorem XClG.entApart {F rs hb ptr it : BitVec 64} {H E start Cn : Nat} {d : DataMem} (h : XClG F rs hb ptr it H E start Cn d)
    {c c' : Nat} (hc : c < Cn) (hc' : c' < Cn) (hne : c ≠ c') {q : BitVec 64}
    (hq : InRange (centry ptr c + 16#64) 8 q) : ¬ InRange (centry ptr c' + 16#64) 8 q := fun hq' ↦ by
  have := h.entNw
  have e1 := centry_len_toNat (ptr := ptr) (c := c) (by omega)
  have e2 := centry_len_toNat (ptr := ptr) (c := c') (by omega)
  rw [Sym.inRange_iff (by omega)] at hq hq'
  omega

omit [Kraken.Labels] in
/-- **A length word written**: chunk `c`'s, from `XLens … c` to `XLens … (c + 1)`. -/
theorem XLens.step {F rs hb ptr it : BitVec 64} {H E start Cn c0 c : Nat} {d0 d d' : DataMem}
    (h : XClG F rs hb ptr it H E start Cn d0) (l : XLens it ptr E c0 c d0 d) (h0 : c0 ≤ c) (hc : c < Cn) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (centry ptr c + 16#64) 8)) (hw : WordAt d' (centry ptr c + 16#64) 8 (xLen E c)) :
    XLens it ptr E c0 (c + 1) d0 d' := by
  refine ⟨fun q hq ↦ hk q (l.kept q hq), fun q hq ↦ ?_, l.it.of_agree fun i hi ↦ ?_, fun c' h0 h1 ↦ ?_⟩
  · have hq' : ¬ InRange (centry ptr c + 16#64) 8 q := fun h' ↦ hq (.inr ⟨c, h0, Nat.lt_succ_self c, h'⟩)
    exact (hs q hq').trans (l.same q fun h' ↦ hq (h'.elim .inl fun ⟨c', a, b, e⟩ ↦ .inr ⟨c', a, by omega, e⟩))
  · exact hs _ (inRange_apart (h.itEnt c hc) h.itNw (h.entNw' hc) (inRange_off0 hi (by decide)))
  · by_cases e : c' = c
    · subst e; exact hw
    · exact (l.lens c' h0 (by omega)).of_agree fun i hi ↦ hs _ (h.entApart (by omega) hc e
        (inRange_off0 hi (by decide)))

end

/-! ## The blocks -/

section
variable [Host] {k k' : Nat} {F sf ptr it pp : BitVec 64} {E start Cn : Nat} {d0 : DataMem} {rs hb : BitVec 64} {H : Nat}
  {seg seg' : List Directive} {f : Label → Label} {fc : FixCuts}

/-- **The first chunk's length** (`.LBB507_98`): to chunk `c0 + 1` (`.LBB507_100`), or to the table's length (`.LBB507_101`) if
it is the last. -/
theorem xf_98G (hp : Placed seg k) (hX : XFixAs fc seg seg' f H) (h : XClG F rs hb ptr it H E start Cn d0)
    {st : MachineState} (hs : XJ98C fc k F rs ptr it E start Cn d0 pp st) :
    Eventually (step1 Host.exe) (fun st' ↦ XJ100C fc k F rs ptr it E start Cn d0 pp (start / 16384 + 1) st' ∨
      XJ101C fc k F rs ptr it E start Cn d0 pp st') st := by
  obtain ⟨hpc, hc, hrsp, hdf, hrcx, hrdx, hr8, hrdi, hrax, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  set c0 := start / 16384 with hc0
  have hcn := h.cn
  have hE := h.eLt
  have hnw := h.entNw
  have hcE : 16384 * c0 < E := by rw [hcn] at hc; unfold chunksOf at hc; omega
  let env : Env := { Env.ofMachine (fc.ρ.view st.data) [(centry ptr c0 + 16#64, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.entM c0 hc i hi), h.entNw' hc⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env x98S (fc.ρ.view st.data) := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (fc.ρ.view st.data) .r8 = centry ptr c0 + 16#64 + BitVec.ofInt 64 (-16)
    rw [hr8, add16_neg16]
  have hv : (BinOp.apply .sub .W64 (reg (fc.ρ.view st.data) .r10) (reg (fc.ρ.view st.data) .rdi)) = BitVec.ofNat 64 E - BitVec.ofNat 64 (16384 * c0) := by
    rw [hr10, hrdi, xsub_apply]
  have hend : (Sym.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2)))
      (.lit 8))).eval env = centry ptr Cn := by
    show BinOp.apply .add .W64 (reg (fc.ρ.view st.data) .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg (fc.ρ.view st.data) .rdx)
      (BinOp.apply .mul .W64 (reg (fc.ρ.view st.data) .rdx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hrcx, hrdx, mul_apply, add_ofNat_apply, mul_apply, add_apply]
    unfold centry
    congr 2
    omega
  have hnext : (Sym.ptr 0 8).eval env = centry ptr (c0 + 1) := centry_next ptr c0
  have hcond : (SBool.cmp .eq .W64 (.ptr 0 8) (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)))).eval env = decide (c0 + 1 = Cn) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 0 8).eval env) (Sym.eval env _) = _
    rw [hnext, hend, ← ofNat_toNat' (centry ptr (c0 + 1)), ← ofNat_toNat' (centry ptr Cn),
      centry_toNat (by omega), centry_toNat (by omega), eq_apply (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  -- The write: chunk `c0`'s length, and nothing else.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      wroteAt 0 0 8 (.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r10) (.reg .rdi)) (.lit 16384)).not (.lit 16384)
        (.bin .sub .W64 (.reg .r10) (.reg .rdi))) S'.mem = true →
      XLens it ptr E c0 (c0 + 1) d0 d.dmem := by
    intro S' d hm hwi hw
    refine l.step h (Nat.le_refl _) hc (hm.kept_ro hwf) (fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_) ?_
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega) (wroteAt_get hw))
      rw [add_ofNat_zero] at this
      have hval : (Sym.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .r10) (.reg .rdi)) (.lit 16384)).not (.lit 16384)
          (.bin .sub .W64 (.reg .r10) (.reg .rdi))).eval env = BitVec.ofNat 64 (xLen E c0) := by
        show (if (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg (fc.ρ.view st.data) .r10) (reg (fc.ρ.view st.data) .rdi))
          (BitVec.ofNat 64 16384)) = true then BitVec.ofNat 64 16384 else
            BinOp.apply .sub .W64 (reg (fc.ρ.view st.data) .r10) (reg (fc.ρ.view st.data) .rdi)) = _
        rw [hv]
        exact xLen_eval hcE (by omega)
      rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (xLen_lt E c0)] at this
      exact this
  have hW := @XFixAs.w98 _ fc seg seg' f H hX
  rw [wXe98] at hW
  refine hW hp hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- The last chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : c0 + 1 = Cn := of_decide_eq_true hc1
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
    rw [← e]
    exact post (d := fc.ρ.view d) hm' rfl rfl
  · -- The next chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ c0 + 1 = Cn := of_decide_eq_false hc1
    have hlt : 16384 * (c0 + 1) < E := by rw [hcn] at e hc; unfold chunksOf at e hc; omega
    have hrax : (Sym.bin .add .W64 (.lit 18446744073709535232) (.bin .sub .W64 (.reg .r10)
        (.bin .shl .W64 (.reg .rax) (.lit 14)))).eval env = BitVec.ofNat 64 (E - 16384 * (c0 + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709535232) (BinOp.apply .sub .W64 (reg (fc.ρ.view st.data) .r10)
        (BinOp.apply .shl .W64 (reg (fc.ρ.view st.data) .rax) (BitVec.ofNat 64 14))) = _
      rw [hr10, hrax, shl_apply _ _ (by decide), xsub_apply, add_apply]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact .done _ (.inl ⟨⟨hpc', by omega, by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hend, hm'.regs .rdx (.lit 16384) rfl, (hm'.regs .rsi _ rfl).trans hnext,
      (hm'.regs .rax _ rfl).trans hrax, (hm'.regs .rdi _ rfl).trans hrax, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, post (d := fc.ρ.view d) hm' rfl rfl⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)

/-- **A next chunk's length** (`.LBB507_100`): to chunk `c + 1`, or to the table's length after the last. -/
theorem xf_100G (hp : Placed seg k) (hX : XFixAs fc seg seg' f H) (h : XClG F rs hb ptr it H E start Cn d0) {c : Nat}
    {st : MachineState} (hs : XJ100C fc k F rs ptr it E start Cn d0 pp c st) :
    Eventually (step1 Host.exe) (fun st' ↦ XJ100C fc k F rs ptr it E start Cn d0 pp (c + 1) st' ∨
      XJ101C fc k F rs ptr it E start Cn d0 pp st') st := by
  obtain ⟨hpc, hc0, hc, hrsp, hdf, hrcx, hrdx, hrsi, hrax, hrdi, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  have hcn := h.cn
  have hE := h.eLt
  have hnw := h.entNw
  have hcE : 16384 * c < E := by rw [hcn] at hc; unfold chunksOf at hc; omega
  let env : Env := { Env.ofMachine (fc.ρ.view st.data) [(centry ptr c + 16#64, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.entM c hc i hi), h.entNw' hc⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env x100S (fc.ρ.view st.data) := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (fc.ρ.view st.data) .rsi = centry ptr c + 16#64 + BitVec.ofInt 64 (-16)
    rw [hrsi, add16_neg16]
  have hnext : (Sym.ptr 0 8).eval env = centry ptr (c + 1) := centry_next ptr c
  have hcond : ((SBool.cmp .eq .W64 (.ptr 0 8) (.reg .rcx)).not).eval env = !decide (c + 1 = Cn) := by
    show (!CmpOp.apply .eq .W64 ((Sym.ptr 0 8).eval env) (reg (fc.ρ.view st.data) .rcx)) = _
    rw [hnext, hrcx, ← ofNat_toNat' (centry ptr (c + 1)), ← ofNat_toNat' (centry ptr Cn),
      centry_toNat (by omega), centry_toNat (by omega), eq_apply (by omega) (by omega)]
    congr 1
    simp only [decide_eq_decide]
    omega
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      wroteAt 0 0 8 (.ite (SBool.cmp .ult .W64 (.reg .rax) (.lit 16384)).not (.reg .rdx) (.reg .rdi)) S'.mem = true →
      XLens it ptr E (start / 16384) (c + 1) d0 d.dmem := by
    intro S' d hm hwi hw
    refine l.step h (Nat.le_of_lt hc0) hc (hm.kept_ro hwf) (fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_) ?_
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega) (wroteAt_get hw))
      rw [add_ofNat_zero] at this
      have hval : (Sym.ite (SBool.cmp .ult .W64 (.reg .rax) (.lit 16384)).not (.reg .rdx) (.reg .rdi)).eval env =
          BitVec.ofNat 64 (xLen E c) := by
        show (if (!CmpOp.apply .ult .W64 (reg (fc.ρ.view st.data) .rax) (BitVec.ofNat 64 16384)) = true then reg (fc.ρ.view st.data) .rdx else
          reg (fc.ρ.view st.data) .rdi) = _
        rw [hrax, hrdx, hrdi, ← xofNat_sub (a := E) (b := 16384 * c) (by omega) (by omega)]
        exact xLen_eval hcE (by omega)
      rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (xLen_lt E c)] at this
      exact this
  have hW := @XFixAs.w100 _ fc seg seg' f H hX
  rw [wXe100] at hW
  refine hW hp hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- The next chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ c + 1 = Cn := by simpa using hc1
    have hlt : 16384 * (c + 1) < E := by rw [hcn] at e hc; unfold chunksOf at e hc; omega
    have hrax' : (Sym.bin .sub .W64 (.reg .rax) (.lit 16384)).eval env = BitVec.ofNat 64 (E - 16384 * (c + 1)) := by
      show BinOp.apply .sub .W64 (reg (fc.ρ.view st.data) .rax) (BitVec.ofNat 64 16384) = _
      rw [hrax, xsub_apply, xofNat_sub (a := E - 16384 * c) (b := 16384) (by omega) (by omega),
        show E - 16384 * c - 16384 = E - 16384 * (c + 1) by omega]
    exact .done _ (.inl ⟨⟨hpc', by omega, by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx, (hm'.regs .rsi _ rfl).trans hnext,
      (hm'.regs .rax _ rfl).trans hrax', (hm'.regs .rdi _ rfl).trans hrax', (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, post (d := fc.ρ.view d) hm' rfl rfl⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
  · -- The last chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : c + 1 = Cn := by simpa using hc1
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩)
    rw [← e]
    exact post (d := fc.ρ.view d) hm' rfl rfl

/-- **The table's length** (`.LBB507_101`): `E` at `hb + 24`; to the dispatch's end done. -/
theorem xf_101G (hp : Placed seg k) (hX : XFixAs fc seg seg' f H) (h : XClG F rs hb ptr it H E start Cn d0)
    {st : MachineState} (hs : XJ101C fc k F rs ptr it E start Cn d0 pp st) :
    Eventually (step1 Host.exe) (XJEndR fc k F rs hb ptr it E start Cn d0 pp) st := by
  obtain ⟨hpc, hrsp, hdf, hr10, hrbx, l⟩ := hs.1
  have hr14 := hs.2
  have hE := h.eLt
  have hnw := h.hdrNw
  have hlnw : NoWrap (hb + BitVec.ofNat 64 24) 8 := by
    unfold NoWrap at hnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hlm : Mapped st.data.dmem (hb + BitVec.ofNat 64 24) 8 := fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact l.kept _ (h.hdrM (24 + i) (by omega))
  let env : Env := { Env.ofMachine (fc.ρ.view st.data) [(hb + BitVec.ofNat 64 24, 8)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hlm, hlnw⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env (x101SH H) (fc.ρ.view st.data) := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (fc.ρ.view st.data) .rbx = hb + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-((H + 24 : Nat) : Int))
    rw [hrbx, sf_of_hb h.hbE 24]
  refine hX.w101 hp hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hk := hm'.kept_ro hwf
  have hs : SameOutside st.data.dmem d.dmem (InRange (hb + BitVec.ofNat 64 24) 8) := fun q hq ↦
    get?_of_unwritten hm' hwf (rs := [0]) rfl fun r hr b sz hb hin ↦ by
      simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
  have hw : WordAt d.dmem (hb + BitVec.ofNat 64 24) 8 E := by
    have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 0) (n := 8) (by omega)
      (wroteAt_get (v := .reg .r10) rfl))
    rw [add_ofNat_zero] at this
    rw [show (Sym.reg .r10).eval env = BitVec.ofNat 64 E from hr10, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- The table's length word is in the `RowSet`'s 32 bytes, apart from `IN_TASK` and the length words.
  have hlenIn : ∀ {q}, InRange (hb + BitVec.ofNat 64 24) 8 q → InRange hb 32 q := fun hq ↦
    inRange_of_add hq (by omega) (by omega)
  refine .done _ ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf, (hm'.regs .rbx _ rfl).trans (sf_of_hb h.hbE 24),
    fun q hq ↦ hk q (l.kept q hq), fun q hq ↦ ?_, l.it.of_agree fun i hi ↦ ?_, hw, fun c h0 h1 ↦ ?_⟩, (hm'.regs .r14 _ rfl).trans hr14⟩
  · simp only [not_or] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact (hs q h2).trans (l.same q fun h' ↦ h'.elim h1 fun ⟨c, a, b, e⟩ ↦ h3 ⟨c, a, b, e⟩)
  · refine hs _ fun hq ↦ inRange_apart h.itHdr h.itNw hnw (inRange_off0 hi (by decide)) (hlenIn hq)
  · exact (l.lens c h0 h1).of_agree fun i hi ↦ hs _ fun hq ↦
      inRange_apart (h.lenEnt c h1) hlnw (h.entNw' h1) hq (inRange_off0 hi (by decide))

omit [Host] in
/-- With no chunk to set, `XLens` from `c0` to any `c ≤ c0` is the same. -/
theorem XLens.empty {it ptr : BitVec 64} {E c0 c c' : Nat} {d0 d : DataMem} (l : XLens it ptr E c0 c d0 d) (hc : c ≤ c0)
    (hc' : c' ≤ c0) : XLens it ptr E c0 c' d0 d :=
  ⟨l.kept, fun q hq ↦ l.same q fun h' ↦ hq (h'.elim .inl fun ⟨_, a, b, _⟩ ↦ absurd b (by omega)), l.it,
    fun _ a b ↦ absurd b (by omega)⟩

/-- **`.LBB507_187`**: the first chunk to set is past the chunks (to the table's length), or chunk `c0` (to `.LBB507_98`). -/
theorem xf_187G (hp : Placed seg k) (hp' : Placed seg' k') (hX : XFixAs fc seg seg' f H)
    (h : XClG F rs hb ptr it H E start Cn d0)
    {st : MachineState} (hpp : PpAt fc F pp d0 st.data)
    (l : XLens it ptr E (start / 16384) (start / 16384) d0 st.data.dmem) (hpc : st.pc = Host.addrOf (k' + 0))
    (hrsp : reg (fc.ρ.view st.data) .rsp = F) (hdf : st.data.df = false) (hrax : reg (fc.ρ.view st.data) .rax = BitVec.ofNat 64 (start / 16384))
    (hrdx : reg (fc.ρ.view st.data) .rdx = BitVec.ofNat 64 Cn) (hrcx : reg (fc.ρ.view st.data) .rcx = ptr)
    (hrdi : reg (fc.ρ.view st.data) .rdi = BitVec.ofNat 64 start) (hrbx : reg (fc.ρ.view st.data) .rbx = rs) :
    Eventually (step1 Host.exe) (fun st' ↦ XJ98C fc k F rs ptr it E start Cn d0 pp st' ∨
      XJ101C fc k F rs ptr it E start Cn d0 pp st') st := by
  have hE := h.eLt
  have hst := h.start
  have hcn := h.cn
  have hnw := h.entNw
  have hst64 : start < 2 ^ 64 := by omega
  have hCn64 : Cn < 2 ^ 64 := by omega
  have hc064 : start / 16384 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hst64
  -- The frame is as at `d0`: `IN_TASK` and no length word is in it.
  have hfr : ∀ q, InRange (F - 8#64) 176 q → st.data.dmem.get? q = d0.get? q := fun q hq ↦
    l.same q fun h' ↦ h'.elim (fun hi ↦ inRange_apart (apart_symm h.itFrame) h.frameNw h.itNw hq hi)
      fun ⟨_, a, b, _⟩ ↦ absurd b (by omega)
  let env : Env := { Env.ofMachine (fc.ρ.view st.data) [(F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ l.kept _ (h.frameM i hi), h.frameNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have h1' : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env x187S (fc.ρ.view st.data) := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (fc.ρ.view st.data) .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hF24 : env.load 0 24 8 = BitVec.ofNat 64 E :=
    frame_load (env := env) rfl rfl (h.fE.of_agree fun i hi ↦ hfr _ (frame_byte (o := 16) (by omega)))
  have h88 : ∀ {S' : SState} {d : MachineData}, Match env S' (fc.ρ.view d) →
      S'.reg .r14 = (if fc.pl then some (.load 0 96 8) else some (.reg .r14)) → reg (fc.ρ.view d) .r14 = pp := by
    intro S' d hm hv
    unfold PpAt at hpp
    split at hv <;> rename_i hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hpp
    · exact (hm.regs .r14 _ hv).trans ((frame_load (env := env) rfl rfl (hpp.of_agree fun i hi ↦ hfr _ (frame_byte (o := 88) (by omega)))).trans
        (ofNat_toNat' _))
    · exact (hm.regs .r14 _ hv).trans hpp
  have hcond : ((SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx)).not).eval env = !decide (start / 16384 < Cn) := by
    show (!CmpOp.apply .ult .W64 (reg (fc.ρ.view st.data) .rax) (reg (fc.ρ.view st.data) .rdx)) = _
    rw [hrax, hrdx, ult_apply hc064 hCn64]
  have hdm : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] → d.dmem = st.data.dmem :=
    fun hm hmem ↦ hm.dmem_eq_ro hwf hmem
  have hW := @XFixAs.w187 _ fc seg seg' f H hX
  rw [wXe187] at hW
  refine hW hp' hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- Past the chunks: to the table's length.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : ¬ start / 16384 < Cn := by simpa using hc1
    refine .done _ (.inr ⟨⟨hpc'.trans (hp.label hX.l101), (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r10 _ rfl).trans hF24, (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, h88 hm' rfl⟩)
    show XLens it ptr E (start / 16384) Cn d0 (fc.ρ.view d).dmem
    rw [hdm hm' rfl]
    exact l.empty (Nat.le_refl _) (by omega)
  · -- Chunk `c0`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have e : start / 16384 < Cn := by simpa using hc1
    have hr8 : (Sym.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
        (.lit 2))) (.lit 8))).eval env = centry ptr (start / 16384) := by
      show BinOp.apply .add .W64 (reg (fc.ρ.view st.data) .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg (fc.ρ.view st.data) .rax)
        (BinOp.apply .mul .W64 (reg (fc.ρ.view st.data) .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrcx, hrax, mul_apply, add_ofNat_apply, mul_apply, add_apply,
        show (start / 16384 + start / 16384 * 2) * 8 = 24 * (start / 16384) by omega]
      rfl
    have hrdi' : (Sym.bin .and .W64 (.reg .rdi) (.lit 18446744073709535232)).eval env =
        BitVec.ofNat 64 (16384 * (start / 16384)) := by
      show BinOp.apply .and .W64 (reg (fc.ρ.view st.data) .rdi) (BitVec.ofNat 64 18446744073709535232) = _
      rw [hrdi]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hst64, show 18446744073709535232 % 2 ^ 64 = 18446744073709535232 from rfl,
        and_mask14 hst64, Nat.mod_eq_of_lt (by omega)]
    refine .done _ (.inl ⟨⟨hpc'.trans (hp.label hX.l98), e, (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx, (hm'.regs .r8 _ rfl).trans hr8,
      (hm'.regs .rdi _ rfl).trans hrdi', (hm'.regs .rax _ rfl).trans hrax, (hm'.regs .r10 _ rfl).trans hF24,
      (hm'.regs .rbx _ rfl).trans hrbx, ?_⟩, h88 hm' rfl⟩)
    show XLens it ptr E (start / 16384) (start / 16384) d0 (fc.ρ.view d).dmem
    rw [hdm hm' rfl]
    exact l

/-- **`.LBB507_95`**: `IN_TASK` cleared, the table's words read; to the first chunk to set (`.LBB507_98`, through
`.LBB507_187` when it is not chunk `0`), or to the table's length when there is none. -/
theorem xf_95G (hp : Placed seg k) (hp' : Placed seg' k') (hX : XFixAs fc seg seg' f H) {st : MachineState}
    (h : XClG F rs hb ptr it H E start Cn st.data.dmem) (hpp : PpAt fc F pp st.data.dmem st.data)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg (fc.ρ.view st.data) .rsp = F)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ XJ98C fc k F rs ptr it E start Cn st.data.dmem pp st' ∨
      XJ101C fc k F rs ptr it E start Cn st.data.dmem pp st') st := by
  have hE := h.eLt
  have hst := h.start
  have hcn := h.cn
  have hnw := h.entNw
  have hst64 : start < 2 ^ 64 := by omega
  have hCn64 : Cn < 2 ^ 64 := by omega
  let env : Env := { Env.ofMachine (fc.ρ.view st.data) [(F - 8#64, 176), (it, 1), (hb, 32)] with roRegions := [0, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.itM, h.itNw⟩, ⟨h.hdrM, h.hdrNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr1
    cases h1
    rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact h.itFrame
    · exact h.itHdr
  have hA16 : env.load 0 16 8 = it := by rw [frame_load (env := env) rfl rfl h.fIt, ofNat_toNat']
  have hA88 : env.load 0 88 8 = rs := by rw [frame_load (env := env) rfl rfl h.fSf, ofNat_toNat']
  have hF24 : env.load 0 24 8 = BitVec.ofNat 64 E := frame_load (env := env) rfl rfl h.fE
  have h88 : ∀ {S' : SState} {d : MachineData}, Match env S' (fc.ρ.view d) →
      S'.reg .r14 = (if fc.pl then some (.load 0 96 8) else some (.reg .r14)) → reg (fc.ρ.view d) .r14 = pp := by
    intro S' d hm hv
    unfold PpAt at hpp
    split at hv <;> rename_i hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hpp
    · exact (hm.regs .r14 _ hv).trans ((frame_load (env := env) rfl rfl hpp).trans (ofNat_toNat' _))
    · exact (hm.regs .r14 _ hv).trans hpp
  have hL24 : env.load 2 24 8 = BitVec.ofNat 64 start := eval_load h.hLen
  have hL16 : env.load 2 16 8 = BitVec.ofNat 64 Cn := eval_load h.hCn
  have hL8 : env.load 2 8 8 = ptr := by rw [eval_load (v := ptr.toNat) h.hPtr, ofNat_toNat']
  have hm0 : Match env (x95SH H) (fc.ρ.view st.data) := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg (fc.ρ.view st.data) .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 16 8 = it + BitVec.ofInt 64 0
      rw [hA16, add_ofInt_zero]
    · show env.load 0 88 8 = hb + BitVec.ofInt 64 (-((H : Nat) : Int))
      rw [hA88]
      exact (sf_of_hb0 h.hbE).symm
  have hshr : (Sym.bin .shr .W64 (.load 2 24 8) (.lit 14)).eval env = BitVec.ofNat 64 (start / 16384) := by
    show BinOp.apply .shr .W64 (env.load 2 24 8) (BitVec.ofNat 64 14) = _
    rw [hL24, shr_apply hst64 14 (by decide)]
    rfl
  have c_shr : ((SBool.cmp .eq .W64 (.bin .shr .W64 (.load 2 24 8) (.lit 14)) (.lit 0)).not).eval env =
      !decide (start / 16384 = 0) := by
    show (!CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 (.load 2 24 8) (.lit 14)).eval env) (BitVec.ofNat 64 0)) = _
    rw [hshr, eq_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hst64) (by decide)]
  have c_cn : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval env = decide (Cn = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 16 8) (env.load 2 16 8)) (BitVec.ofNat 64 0) = _
    rw [hL16]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hCn64 (by decide)
  -- After the clear: `IN_TASK` `0`, every other byte as before.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      wroteAt 1 0 1 (.lit 0) S'.mem = true →
      XLens it ptr E (start / 16384) (start / 16384) st.data.dmem d.dmem := by
    intro S' d hm hwi hw
    refine ⟨hm.kept_ro hwf, fun q hq ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_, ?_,
      fun _ a b ↦ absurd b (by omega)⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq (.inl hin)
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) (wroteAt_get hw))
        (by show (BitVec.ofNat 64 0).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
  have hW := @XFixAs.w95 _ fc seg seg' f H hX
  rw [wXe95] at hW
  refine hW hp hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `start / 2^14` not `0`: `.LBB507_187`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    have hpp' : PpAt fc F pp st.data.dmem d := by
      unfold PpAt at hpp ⊢
      split at hpp <;> rename_i hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true]
      · exact hpp
      · exact (hm'.regs .r14 (.reg .r14) rfl).trans hpp
    refine xf_187G hp hp' hX h hpp' (post (d := fc.ρ.view d) hm' rfl rfl) (hpc'.trans (hp'.label hX.l187)) ((hm'.regs .rsp _ rfl).trans
      (fb_add8 F)) (hm'.df.trans hdf) ((hm'.regs .rax _ rfl).trans hshr) ((hm'.regs .rdx _ rfl).trans hL16)
      ((hm'.regs .rcx _ rfl).trans hL8) ((hm'.regs .rdi _ rfl).trans hL24) ((hm'.regs .rbx _ rfl).trans hA88)
  · -- No chunk: to the table's length.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_cn] at hc1
    rw [c_shr] at hc2
    have e1 : Cn = 0 := of_decide_eq_true hc1
    have e2 : start / 16384 = 0 := by simpa using hc2
    refine .done _ (.inr ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r10 _ rfl).trans hF24, (hm'.regs .rbx _ rfl).trans hA88, ?_⟩, h88 hm' rfl⟩)
    exact (post (d := fc.ρ.view d) hm' rfl rfl).empty (Nat.le_refl _) (by omega)
  · -- Chunk `0`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_cn] at hc1
    rw [c_shr] at hc2
    have e1 : ¬ Cn = 0 := of_decide_eq_false hc1
    have e2 : start / 16384 = 0 := by simpa using hc2
    have hr8 : (Sym.load 2 8 8).eval env = centry ptr (start / 16384) := by
      show env.load 2 8 8 = _
      rw [hL8, e2]
      unfold centry
      rw [Nat.mul_zero, add_ofNat_zero]
    have hrdi : (Sym.lit 0).eval env = BitVec.ofNat 64 (16384 * (start / 16384)) := by
      rw [e2]
      rfl
    exact .done _ (.inl ⟨⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rcx _ rfl).trans hL8, (hm'.regs .rdx _ rfl).trans hL16, (hm'.regs .r8 _ rfl).trans hr8,
      (hm'.regs .rdi _ rfl).trans hrdi, (hm'.regs .rax _ rfl).trans hshr, (hm'.regs .r10 _ rfl).trans hF24,
      (hm'.regs .rbx _ rfl).trans hA88, post (d := fc.ρ.view d) hm' rfl rfl⟩, h88 hm' rfl⟩)

/-- **The dispatch's end** (x86-64): from `.LBB507_95` with what it reads (`XCl`), the code clears `IN_TASK`, sets every chunk's
length from chunk `start / 2^14` on, stores the table's length and reaches the test before `dst`'s `free` (`XJEnd`). -/
theorem xf_runR (hp : Placed seg k) (hp' : Placed seg' k') (hX : XFixAs fc seg seg' f H) {st : MachineState}
    (h : XClG F rs hb ptr it H E start Cn st.data.dmem) (hpp : PpAt fc F pp st.data.dmem st.data)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg (fc.ρ.view st.data) .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (XJEndR fc k F rs hb ptr it E start Cn st.data.dmem pp) st := by
  have loop : ∀ r c, Cn - c = r → ∀ st', XJ100C fc k F rs ptr it E start Cn st.data.dmem pp c st' →
      Eventually (step1 Host.exe) (XJ101C fc k F rs ptr it E start Cn st.data.dmem pp) st' := by
    intro r
    induction r with
    | zero => intro c e st' hs; have := hs.1.2.2.1; omega
    | succ r ih =>
      intro c e st' hs
      refine (xf_100G hp hX h hs).bind fun st'' h' ↦ ?_
      rcases h' with h' | h'
      · exact ih (c + 1) (by have := h'.1.2.2.1; omega) st'' h'
      · exact .done _ h'
  refine (xf_95G hp hp' hX h hpp hpc hrsp hdf).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · refine (xf_98G hp hX h h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact (loop _ _ rfl st2 h2).bind fun st3 h3 ↦ xf_101G hp hX h h3
    · exact xf_101G hp hX h h2
  · exact xf_101G hp hX h h1

/-- **The dispatch's end** (`xf_runR`), for a code with no register renamed that loads R14: to `XJEndGC`. -/
theorem xf_runG (hp : Placed seg k) (hp' : Placed seg' k') (hX : XFixCode fc seg seg' f H) {st : MachineState}
    (h : XClG F rs hb ptr it H E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hρ : fc.ρ = .id := by rfl) (hl : fc.pl = true := by rfl) :
    Eventually (step1 Host.exe) (XJEndGC fc k F rs hb ptr it E start Cn st.data.dmem pp) st := by
  refine (xf_runR hp hp' (hX.as hρ hl) h (by unfold PpAt; rw [hl]; exact hpp) hpc (by rw [hρ]; exact hrsp) hdf).mono fun st' h' ↦ ?_
  unfold XJEndR at h'
  rw [hρ] at h'
  exact h'


/-! ## The `XOR` table's instances and the `MUL` table's end -/

/-- **The dispatch's end** (x86-64): from `.LBB507_95` with what it reads (`XCl`), the code clears `IN_TASK`, sets every chunk's
length from chunk `start / 2^14` on, stores the table's length and reaches the test before `dst`'s `free` (`XJEnd`);
`xf_runG` at the `XOR` table's code. -/
theorem xf_run (hp : Placed xEndSeg k) (hp' : Placed x187Seg k') {st : MachineState}
    (h : XCl F sf ptr it E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (XJEnd k F sf ptr it E start Cn st.data.dmem pp) st :=
  xf_runG hp hp' xFixCode h.toG hpp hpc hrsp hdf

/-- **The `MUL` table's dispatch's end** (x86-64): from `.LBB507_203` with what it reads (`XClG`, its header `32` above the
`RowSet`), the code clears `IN_TASK`, sets the `MUL` table's chunks' lengths, stores its length and reaches the test before
`dst`'s `free` (directive 44 of `mulEndSeg`, `XJEndG`); `xf_runG` at the `MUL` table's code. -/
theorem mf_run (hp : Placed mulEndSeg k) (hp' : Placed mul295Seg k') {st : MachineState}
    (h : XClG F rs hb ptr it 32 E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (XJEndG k F rs hb ptr it E start Cn st.data.dmem pp) st :=
  xf_runG hp hp' mulFixCode h hpp hpc hrsp hdf

/-- **The `SET` table's dispatch's end** (x86-64): from `.LRowSetAppend_311` with what it reads (`XClG`, its header `64` above
the `RowSet`), the code clears `IN_TASK`, sets the `SET` table's chunks' lengths, stores its length and reaches the test before
`dst`'s `free` (directive 43 of `setEndSeg`, `XJEndGC setFC`); `xf_runG` at the `SET` table's code. -/
theorem sf_run (hp : Placed setEndSeg k) (hp' : Placed set403Seg k') {st : MachineState}
    (h : XClG F rs hb ptr it 64 E start Cn st.data.dmem) (hpp : WordAt st.data.dmem (slot F 88) 8 pp.toNat)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (XJEndGC setFC k F rs hb ptr it E start Cn st.data.dmem pp) st :=
  xf_runG hp hp' setFixCode h hpp hpc hrsp hdf
end

end


#guard_axioms xFixCode
#guard_axioms mulFixCode
#guard_axioms xf_98G
#guard_axioms xf_100G
#guard_axioms xf_101G
#guard_axioms xf_187G
#guard_axioms xf_95G
#guard_axioms xf_runR
#guard_axioms xf_runG
#guard_axioms mf_run
#guard_axioms setFixCode
#guard_axioms sf_run
#guard_axioms and_mask14
#guard_axioms xf_run

end ProverX64V3Clmul.Trace.Append.Body
