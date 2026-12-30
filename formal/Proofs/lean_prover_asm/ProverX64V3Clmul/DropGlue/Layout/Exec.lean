module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutLayout

/-!
# The blocks of the two drops of a `Layout`, run by the symbolic executor (x86-64)

`cCode` is `drop_glue::<Vec<leaf::Coord>>` (`Bus.LeafCoordVec3`), `lCode` is `drop_glue::<cpu::layout::Layout>`
(`Witness.LayoutLayoutLayout`). Both have the same prologue (`cF`): RBP, R15 to R12, RBX and one word below them.

- `cCode`: R14 is the `Vec`, RBX its buffer, R15 is 40 bytes past the current element's start, R13 is the number of
  elements after it. For a tag of at least `6` it calls itself on the element's `Vec`, 8 bytes into the element. After
  the loop it frees the buffer by a tail call, or returns.
- `lCode`: RBX is the `Layout`. For each of its three `Vec<Block>`s, at `24 j`: R15 is the buffer, RDI the current
block, R13
  one more than the number of blocks left. It calls `cCode` on each block, then frees the buffer. At the end it frees
  the placements' buffer by a tail call, or returns.

The landing pads (from `50` and from `86`) are not run: `free` does not unwind.
-/

namespace ProverX64V3Clmul.DropGlue.Layout

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz tz)

@[expose] public section

/-- The frame of both drops: the six pushed registers above one word. -/
abbrev cF : Fr := ⟨56, 0, [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]⟩

abbrev cCode : List Directive := ProverX64V3Clmul.Bus.LeafCoordVec3.code
abbrev lCode : List Directive := ProverX64V3Clmul.Witness.LayoutLayoutLayout.code

/-- The name of `drop_glue::<Vec<Coord>>`. -/
abbrev cEntry : Label := ProverX64V3Clmul.Bus.LeafCoordVec3.entryLabel

/-- The `n` directives of `b` from `a`. -/
def seg (b : List Directive) (a n : Nat) : List Directive := (b.drop a).take n

/-- The entry: region 1 the value of `n` bytes, at RDI. -/
def eS (n : Nat) : SState := init [72, n] [(.rsp, .ptr 0 ((cF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- A block that reads the value (region 1, `n` bytes, at the register `r`) and `free`'s GOT slot (region 2). -/
def oS (n : Nat) (r : Reg64) : SState :=
  (init [72, n, 8] [(.rsp, .ptr 0 8), (r, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- An element of a `Vec<Coord>`: region 1 its 32 bytes, R15 40 bytes past their start. -/
def lS : SState := init [72, 32] [(.rsp, .ptr 0 8), (.r15, .ptr 1 40)]

/-- No region but the frame. -/
def nS : SState := init [72] [(.rsp, .ptr 0 8)]

/-- What the prologue leaves in the frame. -/
abbrev Pro (S : SState) : Prop :=
  (∀ x ∈ cF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ cF.P + 8) ∧ S.reg .rsp = some (.ptr 0 8)

/-- A call's block: its only write the return address, the callee-saved registers as in `S0`. -/
abbrev CallAt (S0 S : SState) : Prop :=
  S.mem = [⟨0, 0, 8, .retAddr⟩] ∧ S.reg .rsp = some (.ptr 0 0) ∧ keeps S0 S = true

/-- The epilogue before a tail call, and before the return. -/
abbrev Epi (S : SState) (n : Nat) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 ((cF.P + 8 + n : Nat) : Int)) ∧
    ∀ x ∈ cF.saved, S.reg x.1 = some (.load 0 x.2 8)

/-- The callee-saved registers and RSP. -/
abbrev sRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

section
open ProverX64V3Clmul.Bus.LeafCoordVec3 (label_2 label_4 label_5 label_15)

/-- **The blocks of `drop_glue::<Vec<Coord>>`.** -/
abbrev CChk : Prop :=
  cCode.length = 75 ∧ cCode[0]? = some (.label cEntry) ∧ cCode[18]? = some (.label label_4) ∧
  cCode[23]? = some (.label label_2) ∧ cCode[29]? = some (.label label_5) ∧ cCode[41]? = some (.label label_15) ∧
  Runs (seg cCode 0 13) (eS 24) (fun S x ↦ x = .cond (tz 16) label_5 ∧ Pro S ∧ S.reg .r14 = some (.ptr 1 0) ∧
    S.reg .rbx = some (.load 1 8 8) ∧ S.reg .rbp = some (.load 1 16 8)) ∧
  Runs (seg cCode 13 4) nS (fun S x ↦ x = .jump label_2 ∧ S.mem = [] ∧ Same [.rsp, .rbx, .r14] nS S ∧
    S.reg .r13 = some (.bin .add .W64 (.reg .rbp) (.lit 18446744073709551615)) ∧
    S.reg .r15 = some (.bin .add .W64 (.reg .rbx) (.lit 40))) ∧
  Runs (seg cCode 23 3) lS (fun S x ↦ x = .cond (.cmp .ult .W32 (.load 1 0 4) (.lit 6)) label_4 ∧ S.mem = [] ∧
    Same sRegs lS S) ∧
  Runs (seg cCode 26 2) lS (fun S x ↦ x = .call cEntry ∧ CallAt lS S ∧ S.reg .rdi = some (.ptr 1 8)) ∧
  Runs (seg cCode 28 1) nS (fun S x ↦ x = .jump label_4 ∧ S.mem = [] ∧ Same sRegs nS S) ∧
  Runs (seg cCode 18 5) nS (fun S x ↦
    x = .cond (.not (.cmp .addC .W64 (.lit 18446744073709551615) (.reg .r13))) label_5 ∧ S.mem = [] ∧
    Same [.rsp, .rbx, .r14] nS S ∧
    S.reg .r13 = some (.bin .add .W64 (.lit 18446744073709551615) (.reg .r13)) ∧
    S.reg .r15 = some (.bin .add .W64 (.lit 32) (.reg .r15))) ∧
  Runs (seg cCode 29 3) (oS 24 .r14) (fun S x ↦ x = .cond (cz 0) label_15 ∧ S.mem = [] ∧
    Same [.rsp, .rbx, .r14] (oS 24 .r14) S) ∧
  Runs (seg cCode 32 9) (oS 24 .r14) (fun S x ↦ x = .jump "free" ∧ Epi S 0 ∧ S.reg .rdi = some (.reg .rbx)) ∧
  Runs (seg cCode 41 9) (oS 24 .r14) (fun S x ↦ x = .ret (.load 0 (cF.P + 8) 8) ∧ Epi S 8)

end

section
open ProverX64V3Clmul.Witness.LayoutLayoutLayout (entryLabel label_1 label_14 label_16 label_17 label_25 label_27
  label_28 label_36 label_38 label_39)

/-- The labels of `Vec` `j`: its loop, its end, and what follows. -/
def lLabs : Nat → Label × Label × Label
  | 0 => (label_1, label_14, label_16)
  | 1 => (label_17, label_25, label_27)
  | _ => (label_28, label_36, label_38)

/-- **The blocks for `Vec` `j` of a `Layout`**: its loop's test at `14 + 19 j`, its end at `22 + 19 j`. -/
abbrev LChk (j : Nat) : Prop :=
  lCode[14 + 19 * j]? = some (.label (lLabs j).1) ∧ lCode[22 + 19 * j]? = some (.label (lLabs j).2.1) ∧
  lCode[27 + 19 * j]? = some (.label (lLabs j).2.2) ∧
  Runs (seg lCode (14 + 19 * j) 3) nS (fun S x ↦ x = .cond (.cmp .eq .W64 (.reg .r13) (.lit 1)) (lLabs j).2.1 ∧
    S.mem = [] ∧ Same (.rdi :: sRegs) nS S) ∧
  Runs (seg lCode (17 + 19 * j) 2) nS (fun S x ↦ x = .fall ∧ S.mem = [] ∧ Same [.rdi, .rsp, .rbx, .r15] nS S ∧
    S.reg .r12 = some (.bin .add .W64 (.reg .rdi) (.lit 40)) ∧
    S.reg .r13 = some (.bin .sub .W64 (.reg .r13) (.lit 1))) ∧
  Runs (seg lCode (19 + 19 * j) 1) nS (fun S x ↦ x = .call cEntry ∧ CallAt nS S ∧ S.reg .rdi = some (.reg .rdi)) ∧
  Runs (seg lCode (20 + 19 * j) 2) nS (fun S x ↦ x = .jump (lLabs j).1 ∧ S.mem = [] ∧ Same sRegs nS S ∧
    S.reg .rdi = some (.reg .r12)) ∧
  Runs (seg lCode (22 + 19 * j) 3) (oS 88 .rbx) (fun S x ↦ x = .cond (cz (24 * j)) (lLabs j).2.2 ∧ S.mem = [] ∧
    Same [.rsp, .rbx, .r15] (oS 88 .rbx) S) ∧
  Runs (seg lCode (25 + 19 * j) 2) (oS 88 .rbx) (fun S x ↦ x = .call "free" ∧ CallAt (oS 88 .rbx) S ∧
    S.reg .rdi = some (.reg .r15))

/-- The head of the `Vec` at `o`, from `c`. -/
abbrev HChk (c o : Nat) : Prop :=
  Runs (seg lCode c 6) (oS 88 .rbx) (fun S x ↦ x = .fall ∧ S.mem = [] ∧ Same [.rsp, .rbx] (oS 88 .rbx) S ∧
    S.reg .r15 = some (.load 1 (o + 8) 8) ∧ S.reg .rdi = some (.load 1 (o + 8) 8) ∧
    S.reg .r13 = some (.bin .add .W64 (.load 1 (o + 16) 8) (.lit 1)))

/-- **The prologue and the end.** -/
abbrev EChk : Prop :=
  lCode.length = 158 ∧ lCode[0]? = some (.label entryLabel) ∧ lCode[77]? = some (.label label_39) ∧
  Runs (seg lCode 0 14) (eS 88) (fun S x ↦ x = .fall ∧ Pro S ∧ S.reg .rbx = some (.ptr 1 0) ∧
    S.reg .r15 = some (.load 1 8 8) ∧ S.reg .rdi = some (.load 1 8 8) ∧
    S.reg .r13 = some (.bin .add .W64 (.load 1 16 8) (.lit 1))) ∧
  Runs (seg lCode 65 3) (oS 88 .rbx) (fun S x ↦ x = .cond (cz 72) label_39 ∧ S.mem = [] ∧
    Same [.rsp, .rbx] (oS 88 .rbx) S) ∧
  Runs (seg lCode 68 9) (oS 88 .rbx) (fun S x ↦ x = .jump "free" ∧ Epi S 0 ∧ S.reg .rdi = some (.load 1 80 8)) ∧
  Runs (seg lCode 77 9) (oS 88 .rbx) (fun S x ↦ x = .ret (.load 0 (cF.P + 8) 8) ∧ Epi S 8)

end

end

public section

theorem cBlocks : CChk := by and_intros <;> decide +kernel

theorem lBlocks : ∀ j < 3, LChk j
  | 0, _ => by and_intros <;> decide +kernel
  | 1, _ => by and_intros <;> decide +kernel
  | 2, _ => by and_intros <;> decide +kernel
  | _ + 3, h => absurd h (by omega)

theorem lHead1 : HChk 27 24 := by decide +kernel

theorem lHead2 : HChk 46 48 := by decide +kernel

theorem lEnds : EChk := by and_intros <;> decide +kernel

theorem seg_len {b : List Directive} {a n : Nat} (h : a + n ≤ b.length) : (seg b a n).length = n := by
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem seg_in [Host] {b : List Directive} {k a n : Nat} (hp : Placed b k) (h : a + n ≤ b.length) (hn : 0 < n) :
    (seg b a n).IsInfixAt Host.prog (k + a) :=
  (show (seg b a n).IsInfixAt b a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [seg_len h]; exact hn))

end

end ProverX64V3Clmul.DropGlue.Layout
