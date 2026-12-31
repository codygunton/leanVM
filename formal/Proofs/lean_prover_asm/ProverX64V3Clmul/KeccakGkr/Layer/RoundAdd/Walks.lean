module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Cuts
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Cuts
public import ProverX64V3Clmul.Runtime.Publish
public meta import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Trace.Common
public meta import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `Round::add` outside its inner loop: the walks and their facts (x86-64)

Each `ok*` is what a leaf of the walk from the state of `Cuts` gives: where it stops, the registers and the frame's
words that the proof reads later, and which bytes of the frame it may have written (`keepsOff`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)
open ProverX64V3Clmul.Trace (writesIn)

set_option Elab.async false

@[expose] public section

/-- A word plus `8` times an index, plus a constant. -/
abbrev ixW (b i : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 i (.lit 8))
abbrev plS (b : Sym) (n : Nat) : Sym := .bin .add .W64 b (.lit n)

/-- The registers `rs` are the start's. -/
def keepRs (rs : List Reg64) (S : SState) : Bool := rs.all fun r ↦ decide (S.reg r = some (.reg r))

/-- The words `ws` (offset, value) are written in region `0`. -/
def putsW (ws : List (Nat × Sym)) (S : SState) : Bool := ws.all fun p ↦ wroteAt 0 p.1 8 p.2 S.mem

def regsAre (rs : List (Reg64 × Sym)) (S : SState) : Bool := rs.all fun p ↦ decide (S.reg p.1 = some p.2)

/-- The entry's end: RSP `672` below `enFr`, the pushes. -/
def okEn (lf : Leaf) : Bool :=
  decide (lf.stop = .at 12) && writesIn [0, 1] lf.S && keepRs [.rdi, .rsi, .rdx, .rcx] lf.S &&
    regsAre [(.rsp, .bin .sub .W64 enFr (.lit 672)), (.rbp, .ptr 0 40)] lf.S && keepsOff 0 56 [(0, 48)] lf.S.mem &&
    putsW [(0, .reg .rbx), (8, .reg .r12), (16, .reg .r13), (24, .reg .r14), (32, .reg .r15), (40, .reg .rbp)] lf.S

/-- At `memset`'s call. -/
def okSr (lf : Leaf) : Bool :=
  decide (lf.stop = .call "memset" 232) && writesIn [0] lf.S && keepRs [.rbp] lf.S &&
    regsAre [(.rsp, .ptr 0 0), (.rdi, .ptr 0 1224), (.rsi, .lit 0), (.rdx, .lit 1280), (.r12, .lit 0), (.rbx, .load 1 72 8),
      (.r14, .load 1 32 8), (.r15, .ptr 2 0)] lf.S &&
    putsW ((0, .retAddr) :: (104, .load 1 56 8) :: (40, .reg .rcx) :: (48, .reg .rsi) ::
      (List.range 50).map fun i ↦ (664 + 8 * i, .lit (srcStack.getD i 0))) lf.S

/-- Lane `q` of the broadcast constants. -/
def bcWords : List (Nat × Sym) := (List.range 4).flatMap fun q ↦
  [(4288 + 8 * q, .load 1 88 8), (4256 + 8 * q, .load 1 48 8), (4224 + 8 * q, .load 1 56 8), (4192 + 8 * q, .load 1 64 8)]

/-- At the outer loop's first arrival. -/
def okBc (lf : Leaf) : Bool :=
  decide (lf.stop = .at 257) && writesIn [0] lf.S && keepRs [.rbp, .r12] lf.S &&
    regsAre [(.rsp, .ptr 0 0), (.rax, .lit 25), (.rcx, .lit 0)] lf.S &&
    putsW (bcWords ++ [(104, .reg .r14), (88, plS (.reg .r14) 38400), (80, plS (.reg .r14) 76800), (72, .load 2 0 8),
      (64, .load 2 16 8), (56, .load 2 32 8), (48, .load 2 48 8), (24, .ptr 1 0)]) lf.S &&
    keepsOff 0 4736 [(24, 32), (48, 96), (104, 112), (4192, 4320)] lf.S.mem

/-- The run's two sources, at the outer loop's head. -/
abbrev ohT1 : Sym := .loadx 0 656 (.reg .rcx) 8
abbrev ohT2 : Sym := .loadx 0 664 (.reg .rcx) 8

/-- At the inner loop's first arrival. -/
def okOh (lf : Leaf) : Bool :=
  decide (lf.stop = .at 289) && writesIn [0] lf.S && keepRs [.rbp] lf.S &&
    regsAre [(.rsp, .ptr 0 0), (.rax, .lit 0), (.r11, .lit 16), (.rsi, ixW (.load 0 96 8) (.reg .r12)),
      (.rdi, ixW (.load 0 72 8) ohT1), (.r8, ixW (.load 0 64 8) ohT1), (.rbx, ixW (.load 0 56 8) ohT1),
      (.r15, ixW (.load 0 48 8) ohT1), (.rcx, ixW (.load 0 72 8) ohT2), (.r12, ixW (.load 0 64 8) ohT2),
      (.r9, ixW (.load 0 56 8) ohT2), (.r10, ixW (.load 0 48 8) ohT2)] lf.S &&
    putsW [(120, .reg .rax), (112, .reg .rcx), (128, .reg .r12), (152, ixW (.load 0 104 8) (.reg .r12)),
      (144, ixW (.load 0 88 8) (.reg .r12)), (136, ixW (.load 0 80 8) (.reg .r12))] lf.S &&
    keepsOff 0 4736 [(112, 160)] lf.S.mem

/-- The outer loop goes on. -/
abbrev olGo : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.load 0 120 8) (.lit 1)) (.lit 0))

def okOl (lf : Leaf) : Bool :=
  decide (lf.S.mem = []) && keepRs [.rbp] lf.S &&
    regsAre [(.rsp, .ptr 0 0), (.rax, .bin .sub .W64 (.load 0 120 8) (.lit 1)), (.rcx, .bin .add .W64 (.lit 16) (.load 0 112 8)),
      (.r12, .bin .add .W64 (.lit 64) (.load 0 128 8))] lf.S &&
    ((decide (lf.stop = .at 257) && decide ((olGo, true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 660) && decide ((olGo, false) ∈ lf.conds)))

/-- Word `k` of the six an accumulator's slots combine to, before the walk's own order. -/
def cbW (m k : Nat) : Sym :=
  xorS (if k < 5 then xorS (.load 0 (accOff m k 0) 8) (.load 0 (accOff m k 2) 8) else .lit 0)
    (if 0 < k ∧ k ≤ 5 then xorS (.load 0 (accOff m (k - 1) 1) 8) (.load 0 (accOff m (k - 1) 3) 8) else .lit 0)

/-- The word a walk leaves at frame offset `o`, if one write covers it, checked against `v`. -/
def xorAtS (r o : Nat) (v : Sym) (S : SState) : Bool :=
  match findWrite r o S.mem with
  | some (u, _) => wroteAt r o 8 u S.mem && XorForm.check u v
  | none => false

/-- The lanes of a vector register are `vs`, the sums `ebS` kept whole. -/
def lanesAre (r : RegMm) (vs : List Sym) (S : SState) : Bool :=
  match S.vreg r with
  | some ls => decide (ls.length ≤ vs.length) &&
      (List.range vs.length).all fun j ↦ XorForm.checkA [ebS 0 24, ebS 1 24, ebS 2 24] (vlaneAt ls j) (vs.getD j (.lit 0))
  | none => false

/-- At the products' loop. -/
def okCb (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1011) && writesIn [0] lf.S && keepRs [.rbp] lf.S &&
    regsAre [(.rsp, .ptr 0 0), (.rax, .lit 0), (.rsi, .load 0 40 8)] lf.S &&
    (List.range 8).all (fun m ↦ (List.range 6).all fun k ↦ xorAtS 0 (2592 + 48 * m + 8 * k) (cbW m k) lf.S) &&
    lanesAre .mm0 [ebS 0 24, ebS 1 24] lf.S && lanesAre .mm1 [ebS 1 24, ebS 1 24] lf.S && lanesAre .mm2 [ebS 2 24, .lit 0] lf.S &&
    lanesAre .mm3 [.lit 0, .lit 0] lf.S && keepsOff 0 4736 [(160, 656), (1056, 4192)] lf.S.mem

/-- Word `k` of sum `m` after the product. -/
def mlW (m k : Nat) : Sym :=
  mlOut (fun a ↦ .load 0 (2592 + 48 * m + 8 * a) 8) .var (fun k ↦ .load 1 (72 * m + 8 * k) 8) k

/-- At the return. -/
def okMl (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 2 48 8)) && writesIn [1] lf.S &&
    regsAre [(.rsp, .ptr 2 56), (.rbx, .load 2 0 8), (.r12, .load 2 8 8), (.r13, .load 2 16 8), (.r14, .load 2 24 8),
      (.r15, .load 2 32 8), (.rbp, .load 2 40 8)] lf.S &&
    (List.range 8).all fun m ↦ (List.range 9).all fun k ↦ xorAtS 1 (72 * m + 8 * k) (mlW m k) lf.S

end

public section

sym_walk wEn := run code jumps [12] 0 enS
sym_walk wSr := run code jumps [232] 12 srS
sym_walk wBc := run code jumps [257] 232 bcS0
sym_walk wOh := run code jumps [289] 257 ohS
sym_walk wOl := run code jumps [257, 660] 653 olS
sym_walk wCb := run code jumps [1011] 660 cbS
sym_walk wMl := run code jumps [] 1011 mlS

theorem okEn_run : ∃ lv, run code jumps [12] 0 enS = some lv ∧ lv.all okEn = true := ⟨_, wEn, by heavy_decide⟩
theorem okSr_run : ∃ lv, run code jumps [232] 12 srS = some lv ∧ lv.all okSr = true := ⟨_, wSr, by heavy_decide⟩
theorem okBc_run : ∃ lv, run code jumps [257] 232 bcS0 = some lv ∧ lv.all okBc = true := ⟨_, wBc, by heavy_decide⟩
theorem okOh_run : ∃ lv, run code jumps [289] 257 ohS = some lv ∧ lv.all okOh = true := ⟨_, wOh, by heavy_decide⟩
theorem okOl_run : ∃ lv, run code jumps [257, 660] 653 olS = some lv ∧ lv.all okOl = true := ⟨_, wOl, by heavy_decide⟩
theorem okCb_run : ∃ lv, run code jumps [1011] 660 cbS = some lv ∧ lv.all okCb = true := ⟨_, wCb, by heavy_decide⟩
theorem okMl_run : ∃ lv, run code jumps [] 1011 mlS = some lv ∧ lv.all okMl = true := ⟨_, wMl, by heavy_decide⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
