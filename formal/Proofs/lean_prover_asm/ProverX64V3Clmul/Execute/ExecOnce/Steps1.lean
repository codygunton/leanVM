module

public import ProverX64V3Clmul.Execute.ExecOnce.Walks1
import all ProverX64V3Clmul.Execute.ExecOnce.Walks1
public import ProverX64V3Clmul.Execute.ExecOnce.Steps0
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): the steps of P1's first buffers (82 to 134)

`Plan::new`'s first two buffers (`execute.rs`, `Plan::new`): the index table, `calloc(4 n, 1)` for
the `n` ops (a `u32` per `pc`, zero for none), and the events' buffer, `malloc(32 h)` for the `h`
entries of the hint map. Each step goes from a cut of `ExecOnce.Cuts1` to the next, or to a stop.

`Entry1 c nc h`: what these steps read of the program beyond `Entry`: `n` (`nc`) the ops' length at
`16`, `4 n` without overflow; `h` the hint map's items at `96`, `32 h` at most `2^63 - 8`. The glue
(`ExecOnce.Glue1`) gives both from `ProgramLaws` and the program's live blocks (`VecIn`'s `NoWrap` of
the ops; the hint map's table, a live block of fewer than `2^63` bytes).

The facts at each cut (`P1Base`: the direction flag, `main_frame` below `MAX_CELLS`, no stream given
twice, ghost 31 `n`):

- `PCal` at `calRet`: `n ≠ 0`; a non-null result (ghost 32) a live block of `4 n` zeros;
- `PSz` at `sz`: the index table (`IdxOk`): `n = 0` and the dangling `4`, or a live block of `4 n`
  zeros at ghost 32, the function's only block;
- `PMal` at `mal`: and ghost 33 `h`;
- `PMalRet` at `malRet`: `h ≠ 0`; a non-null result (ghost 34) a live block of `32 h` bytes;
- `PHm` at `hloop`: the events' buffer (ghost 34) and capacity (ghost 35): `h = 0`, the dangling `8`
  and `0`, or the block of `32 h` bytes and `h`.

The steps: `ok_step`, `calRet_step` (null: `handle_error`, a stop), `sz_step` (`32 h` fits),
`mal_step`, `malRet_step` (null: `handle_error`, a stop).

Every stop here is `handle_error` after an allocation returned null, with the alignment in RDI: a failed allocation
(`AllocAbort`). The capacity
overflow at 119 (`32 h > isize::MAX - 7`, `handle_error` with RDI zero) is an internal panic, not an
allocation failure: `sz_step` shows it dead, from `Entry1.hintsFit`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **What P1's first buffers read of the program**: the ops' length `nc` at `16` and the hint map's
items `h` at `96`, `4 nc` without overflow, `32 h` within `Layout::array`'s bound for an alignment
of `8`. -/
structure Entry1 [Kraken.Labels] (c : Call) (nc h : Nat) : Prop where
  code : WordAt c.m0.dmem (c.prog + 16#64) 8 nc
  codeLt : 4 * nc < 2 ^ 64
  hints : WordAt c.m0.dmem (c.prog + 96#64) 8 h
  hintsFit : 32 * h ≤ 2 ^ 63 - 8

theorem Entry1.hintsLt [Host] {c : Call} {nc h : Nat} (he1 : Entry1 c nc h) :
    32 * h < 2 ^ 64 := by
  have := he1.hintsFit
  omega

/-- **The code's test of the events' buffer's size** (104 to 117), `x` the map's items: `x` below
`2^59` (`setne`) and `32 x` at most `2^63 - 8` (`seta`), the two flags' `or` zero. -/
def fitS (x : Sym) : SBool :=
  .cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775800)
      (.ite (.and (.not (.cmp .ult .W64 (.bin .shl .W64 x (.lit 5)) (.lit 9223372036854775800)))
        (.not (.cmp .eq .W64 (.bin .shl .W64 x (.lit 5)) (.lit 9223372036854775800))))
        (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .shr .W64 x (.lit 59))
      (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 x (.lit 59)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

/-- `n` zero bytes at `p`. -/
def Zeros (d : DataMem) (p : BitVec 64) (n : Nat) : Prop := BytesAt d p (List.replicate n 0)

/-- **The index table** (ghost 32), the function's blocks `bl` so far: `nc = 0` and the dangling
`4`, or one block of `4 nc` zeros. -/
def IdxOk (nc : Nat) (g : Nat → BitVec 64) (d : DataMem) (bl : List Region) : Prop :=
  (nc = 0 ∧ g 32 = 4#64 ∧ bl = []) ∨ (nc ≠ 0 ∧ bl = [(g 32, 4 * nc)] ∧ Zeros d (g 32) (4 * nc))

section
variable [Host]

/-- Every P1 cut's facts; ghost 30 is `main_frame`, ghost 36 the first pages' cells `max(main_frame, 2)`. -/
structure P1Base (c : Call) (nc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  mf : c.mf < maxCells
  none : ¬ c.GivenTwice
  g31 : g 31 = BitVec.ofNat 64 nc
  g30 : g 30 = BitVec.ofNat 64 c.mf
  g36 : g 36 = BitVec.ofNat 64 (max c.mf 2)

/-- After `calloc` (`calRet`). -/
structure PCal [Host] (c : Call) (nc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends P1Base c nc g d where
  nz : nc ≠ 0
  null : g 32 = 0 → Host.refuses
  rt : g 32 ≠ 0 → ∃ σ', c.fr.RtNow σ' [(g 32, 4 * nc)] d ∧ Zeros d.dmem (g 32) (4 * nc)

/-- The index table stored (`sz`). -/
structure PSz (c : Call) (nc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends P1Base c nc g d where
  rt : ∃ σ' bl, c.fr.RtNow σ' bl d ∧ IdxOk nc g d.dmem bl

/-- `32 h` fits (`mal`). -/
structure PMal (c : Call) (nc h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PSz c nc g d where
  g33 : g 33 = BitVec.ofNat 64 h

/-- After `malloc(32 h)` (`malRet`). -/
structure PMalRet [Host] (c : Call) (nc h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends P1Base c nc g d where
  g33 : g 33 = BitVec.ofNat 64 h
  hnz : h ≠ 0
  null : g 34 = 0 → Host.refuses
  rt : g 34 ≠ 0 → ∃ σ' bl, c.fr.RtNow σ' ((g 34, 32 * h) :: bl) d ∧ IdxOk nc g d.dmem bl ∧
    (nc ≠ 0 → Apart (g 34) (32 * h) (g 32) (4 * nc))

/-- **At the hint map's loop** (`hloop`): the index table, the events' buffer and capacity. -/
structure PHm (c : Call) (nc h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends P1Base c nc g d where
  g33 : g 33 = BitVec.ofNat 64 h
  rt : ∃ σ' bl eb, c.fr.RtNow σ' (eb ++ bl) d ∧ IdxOk nc g d.dmem bl ∧
    ((h = 0 ∧ g 34 = 8#64 ∧ g 35 = 0#64 ∧ eb = []) ∨
      (h ≠ 0 ∧ g 35 = BitVec.ofNat 64 h ∧ eb = [(g 34, 32 * h)] ∧
        (nc ≠ 0 → Apart (g 34) (32 * h) (g 32) (4 * nc))))

end

end

public section

variable [Host] {k : Nat} {c : Call} {nc h : Nat}

/-! ## Values -/

omit [Host] in
theorem scratchRet_of_scratch' {m : MachineData} {S : Nat} {a : BitVec 64} (hs : scratch m S a) :
    scratchRet m S a := by
  unfold scratch at hs; unfold scratchRet InRange at *; omega

/-- `x & x = 0`, `x` the value `n`. -/
theorem nzE {E : Env} {x : Sym} {n : Nat} (hx : x.eval E = BitVec.ofNat 64 n) (hlt : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hx]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- `x & x = 0` on a ghost. -/
theorem zE {E : Env} {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval E =
      decide (E.vars j = 0#64) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- **The clamp of `main_frame`** (`cmp $3; mov $2; cmovae`) is `max(main_frame, 2)`. -/
theorem clamp_eval {E : Env} {mf : Nat} (h30 : E.vars 30 = BitVec.ofNat 64 mf) (hlt : mf < maxCells) :
    clampS.eval E = BitVec.ofNat 64 (max mf 2) := by
  have hm : mf < 2 ^ 32 := Nat.lt_trans hlt (by decide)
  have ht : (BitVec.ofNat 64 mf).setWidth 32 = BitVec.ofNat 32 mf := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mf < 2 ^ 64)]
  have hw : ((BitVec.ofNat 32 mf).setWidth 64) = BitVec.ofNat 64 mf := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  have hc : (SBool.cmp .ult .W32 (.var 30) (.lit 3)).eval E = decide (mf < 3) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, h30]
    show ((BitVec.ofNat 64 mf).setWidth 32).ult ((BitVec.ofNat 64 3).setWidth 32) = _
    rw [ht, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
    rfl
  have he : clampS.eval E = if (!(SBool.cmp .ult .W32 (.var 30) (.lit 3)).eval E) = true then
      ((E.vars 30).setWidth 32).setWidth 64 else BitVec.ofNat 64 2 := rfl
  rw [he, hc]
  by_cases h : mf < 3
  · rw [decide_eq_true h, show max mf 2 = 2 by omega]
    rfl
  · rw [decide_eq_false h, show max mf 2 = mf by omega, h30, ht, hw]
    rfl

omit [Host] in
/-- `shl $5` of `h` is `32 h`. -/
theorem shl5_apply (hlt : 32 * h < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 h) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * h) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : h < 2 ^ 64),
    Nat.mod_eq_of_lt (by show h * 32 < 2 ^ 64; omega)]
  simp only [Width.bits]
  omega

/-- `32 h`, as `shl $5` forms it. -/
theorem eval_h32 {E : Env} (h33 : E.vars 33 = BitVec.ofNat 64 h) (hlt : 32 * h < 2 ^ 64) :
    h32S.eval E = BitVec.ofNat 64 (32 * h) := by
  simp only [h32S, Sym.eval]
  rw [h33]
  exact shl5_apply hlt

/-- **The test passes** for `32 h ≤ 2^63 - 8`. -/
theorem fitS_true {E : Env} {x : Sym} (hx : x.eval E = BitVec.ofNat 64 h)
    (hle : 32 * h ≤ 2 ^ 63 - 8) : (fitS x).eval E = true := by
  have h5 : BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * h) := by
    rw [hx]
    exact shl5_apply (by omega)
  have h59 : BinOp.apply .shr .W64 (x.eval E) (BitVec.ofNat 64 59) = 0#64 := by
    rw [hx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 59) = 59 from rfl]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 h >>> 59).toNat = 0
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  have hc : (!(BitVec.ofNat 64 (32 * h)).ult (BitVec.ofNat 64 9223372036854775800) &&
      !(BitVec.ofNat 64 (32 * h) == BitVec.ofNat 64 9223372036854775800)) = false := by
    by_cases he : 32 * h = 9223372036854775800
    · rw [he, beq_self_eq_true, Bool.not_true, Bool.and_false]
    · have hlt : (BitVec.ofNat 64 (32 * h)).ult (BitVec.ofNat 64 9223372036854775800) = true := by
        rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 32 * h < 2 ^ 64)]
        show 32 * h < 9223372036854775800
        omega
      rw [hlt, Bool.not_true, Bool.false_and]
  simp only [fitS, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  rw [h5, h59, hc]
  decide +kernel

/-- **A word of the program** at a cut whose dirty range is the frame, as at the entry. -/
theorem prog_load (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c B P g st) {o : Nat} (ho : o + 8 ≤ 216) :
    (B.envAt k g st.data).load 2 o 8 =
      BitVec.ofNat 64 (wordOf c.m0.dmem (c.prog + BitVec.ofNat 64 o) 8) := by
  have hb : (B.envAt k g st.data).base 2 = c.prog := by
    rw [Env.base_eq (show (B.envAt k g st.data).regions[2]? = some (g Reg64.rsi.idx, 216) by
      show (B.regions g)[2]? = _
      rw [Cut.regions_get, hrs]
      rfl)]
    exact hA.fixed.regs .rsi
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
  congr 1
  apply wordOf_congr
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact area_same he hrs hd hA he.prog (by omega)

/-- `n`, the ops' length, at a P1 cut. -/
theorem n_load (he : Entry c) (he1 : Entry1 c nc h) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c B P g st) :
    (B.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 nc := by
  rw [prog_load he hrs hd hA (o := 16) (by decide), he1.code.2]

/-- `h`, the hint map's items, at a P1 cut. -/
theorem h_load (he : Entry c) (he1 : Entry1 c nc h) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c B P g st) :
    (B.envAt k g st.data).load 2 96 8 = BitVec.ofNat 64 h := by
  rw [prog_load he hrs hd hA (o := 96) (by decide), he1.hints.2]

/-- **Every region of a P1 cut is clean**: the frame, the four arguments, the GOT slots (their
bases from the cut's labels). -/
theorem p1_clean (he : Entry c) {B : Cut2} (hrs : B.rs = baseRs) (hl : B.labels = baseLabels)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c B P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hgot : ∀ (l : Label) (j : Nat), baseLabels.lookup (gotLabel l) = some j →
      (B.envAt k g st.data).base j = gotAddr l :=
    fun l j h => hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hl]; exact h)
  have hreg : (B.envAt k g st.data).regions = baseRs.map fun p => (g p.1, p.2) := by
    show B.regions g = _
    rw [Cut.regions, hrs]
  rw [hreg] at hr
  simp only [baseRs, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr, hb with
  | 0, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, hr, hb => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, hr, hb => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, hr, hb => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, hr, hb => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, hr, hb => cases hr; rw [← hb, hgot "malloc" 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, hr, hb => cases hr; rw [← hb, hgot "calloc" 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, hr, hb => cases hr; rw [← hb, hgot "free" 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, hr, hb => cases hr; rw [← hb, hgot "memcpy" 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, hr, hb => cases hr; rw [← hb, hgot "bcmp" 9 (by decide)]; exact he.ok.got_clean (by decide)
  | _ + 10, hr, _ => simp at hr

/-! ## The function's blocks across a leaf and a call -/

/-- **A block's zeros after a leaf** that writes only the frame. -/
theorem zeros_leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtC k c B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    (hW : writesWithin S lim0 = true) {σ' : RtState} {bl : List Region}
    (hrt : c.fr.RtNow σ' bl st.data) {b : Region} (hb : b ∈ bl) (hz : Zeros st.data.dmem b.1 b.2) :
    Zeros st1.data.dmem b.1 b.2 := fun i hi => by
  have hi' : i < b.2 := by simpa using hi
  rw [hm.sameOutside_within hA.wf hW _ ?_]
  · exact hz i hi
  rintro ⟨q, hq, b', sz', hb', h1, h2⟩
  rw [lim0, List.mem_singleton] at hq
  subst hq
  rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq,
    show g 17 = c.fr.base from hA.fixed.base_eq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  obtain ⟨j, hj, he'⟩ := addr_of_range (b := c.fr.base) (a := b.1 + BitVec.ofNat 64 i)
    (n := frameSize + 8) (by omega) (by omega)
  exact Fr.heapish_not_clean (hrt.heapish hb i hi') he.ok.frame_clean hj he'

/-- **A block's zeros after a call into the runtime** from the frame's base. -/
theorem zeros_call (he : Entry c) {σ' σ'' : RtState} {bl : List Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' bl d1) (hd : rspOf d1 = c.fr.base)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2) {b : Region} (hb : b ∈ bl)
    (hz : Zeros d1.dmem b.1 b.2) : Zeros d2.dmem b.1 b.2 := fun i hi => by
  have hi' : i < b.2 := by simpa using hi
  rw [hpost.2.2.2.1 _ ?_]
  · exact hz i hi
  obtain ⟨hmap, -, hH⟩ := hrt.handed b hb
  rintro (h | h | h | h)
  · exact (hH i hi').2.1 h
  · exact he.ok.not_scratchRet_of_heapish (hrt.heapish hb i hi')
      (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
  · exact h
  · have := hmap i hi'
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

omit [Host] in
/-- **A new block is apart from a live one**: each byte of the first the runtime's or not data
memory, each of the second data memory and not the runtime's. -/
theorem apart_fresh {σ' : RtState} {d : DataMem} {p q : BitVec 64} {n m : Nat} (hn : 0 < n)
    (hm : 0 < m) (hp : ∀ i < n, σ'.own (p + BitVec.ofNat 64 i) ∨
      (d.get? (p + BitVec.ofNat 64 i)).isNone)
    (hq : ∀ i < m, ¬σ'.own (q + BitVec.ofNat 64 i) ∧ (d.get? (q + BitVec.ofNat 64 i)).isSome) :
    Apart p n q m := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hm hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases hp i hi with h | h
  · exact (hq j hj).1 (by rw [← hj']; exact h)
  · have := (hq j hj).2
    rw [← hj', Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- **The index table after a leaf** that writes only the frame. -/
theorem idx_leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtC k c B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    (hW : writesWithin S lim0 = true) {σ' : RtState} {bl0 bl : List Region}
    (hrt : c.fr.RtNow σ' bl0 st.data) (hsub : ∀ b ∈ bl, b ∈ bl0) (h32 : g' 32 = g 32)
    (hI : IdxOk nc g st.data.dmem bl) : IdxOk nc g' st1.data.dmem bl := by
  rw [IdxOk, h32]
  rcases hI with hI | ⟨h0, rfl, hz⟩
  · exact .inl hI
  · exact .inr ⟨h0, rfl, zeros_leaf he hrs hA hm hW hrt (hsub _ (List.mem_singleton_self _)) hz⟩

/-! ## The steps -/

/-- **`ok`'s step**: `n = 0` to `sz`, or `calloc(4 n, 1)`'s return at `calRet`. -/
theorem ok_step (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc h)
    (hcal : CallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c ok (POk c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c sz (PSz c nc) g' st') ∨
      ∃ g', AtC k c calRet (PCal c nc) g' st') st := by
  have hO : POk c g st.data := hA.p
  obtain ⟨hk0, hk1⟩ := ok_ok1
  obtain ⟨hrsp, hrdi, hrsi⟩ := cal_call
  set E := ok.envAt k g st.data with hE
  have hn : E.load 2 16 8 = BitVec.ofNat 64 nc := n_load he he1 (more := []) rfl rfl hA
  have hnlt : nc < 2 ^ 64 := by have := he1.codeLt; omega
  have hz := nzE (E := E) (x := .load 2 16 8) hn hnlt
  have h36 : clampS.eval E = BitVec.ofNat 64 (max c.mf 2) := clamp_eval hO.g30 hO.mf
  refine At2.walk hp hA wOk1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = 0`: the dangling index table `4`, to `sz`
    have h0 : nc = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + sz.i) := hpc
    have hrt1 := rtNow_leaf hA hO.rt hm (edgeOk2_within hk0)
      (frame_writes he (more := []) rfl hA hO.rt)
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (frame_cov (A := ok) (B := sz) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
      ⟨⟨hm.df.trans hO.df, hO.mf, hO.none, hn, hO.g30, h36⟩, c.σ, [], hrt1, .inl ⟨h0, rfl, rfl⟩⟩⟩)
  · -- `calloc(4 n, 1)`
    have hnz : nc ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hW := callOk2_within hk1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hreg0 := region0 (B := ok) (more := []) rfl hA
    have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrt1 : c.fr.RtNow c.σ [] st1.data :=
      rtNow_leaf hA hO.rt hm hW (frame_writes he (more := []) rfl hA hO.rt)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hO.df
    have hdi : (reg st1.data .rdi).toNat = 4 * nc := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi]
      show (BinOp.apply .mul .W64 (E.load 2 16 8) (BitVec.ofNat 64 4)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, hn, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hnlt, show (4 : Nat) % 2 ^ 64 = 4 from rfl,
        Nat.mod_eq_of_lt (by have := he1.codeLt; omega : nc * 4 < 2 ^ 64)]
      omega
    have hsi : (reg st1.data .rsi).toNat = 1 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi _ hrsi]
      rfl
    have hnn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 4 * nc := by
      rw [hdi, hsi, Nat.mul_one]
    refine (At2.call (B := calRet) (P' := PCal c nc) (H' := heap c) hA hm hpc (hcal c.σ)
      ⟨hpre, by rw [hnn]; omega, (by call_rule hdf1)⟩ rfl (σ := σOk) (res := [(.rax, 32)]) (resM := [])
      (p := 10) (lim := lim0) (clim := []) (cp := [])
      (Rc := c.fr.rtFoot c.σ st1.data fun _ ↦ False) hk1 fun st2 hq => ?_).mono
      fun _ h => .inr ⟨_, h⟩
    obtain ⟨⟨σ'', ⟨hpost, hcase, hh⟩, hzero⟩, hdf2⟩ := hq
    have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h => h.elim) hpost
      (E := E) (B := calRet) (g' := gC σOk [(.rax, 32)] [] E st2.data) (p := 10) (clim := [])
      (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi => ⟨fun h => hA.outer r b n hr (by simp [ok]) i hi (.inl h),
        fun h => hA.outer r b n hr (by simp [ok]) i hi (he.ok.scratch_out hrsp1 h), id⟩)
    refine ⟨hce, (fun x hx => by cases hx), fresh2_none (B := calRet) (p := 10) (by decide),
      (fun q hq => by cases hq), (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rw [List.append_nil] at ha
      exact (frame_cov (A := ok) (B := calRet) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl) a ha).elim
        .inl fun h => .inr (.inl h)
    · have h32 : gC σOk [(.rax, 32)] [] E st2.data 32 = reg st2.data .rax := rfl
      refine ⟨⟨hdf2, hO.mf, hO.none, hn, hO.g30, h36⟩, hnz, fun h0 => hcase.elim (·.2.2) fun e => absurd h0 e.1, fun hne => ?_⟩
      rw [h32] at hne ⊢
      rcases hcase with ⟨h0, -⟩ | ⟨-, hH, -, hlive⟩
      · exact absurd h0 hne
      · rw [hnn] at hH hlive
        have hz' := (hzero hne).2
        rw [hnn] at hz'
        exact ⟨σ'', Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh, hz'⟩

/-- **`calRet`'s step**: a block, to `sz`; null, `handle_error`'s stop. -/
theorem calRet_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c calRet (PCal c nc) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c sz (PSz c nc) g' st') ∨
      AllocAbort st') st := by
  have hC : PCal c nc g st.data := hA.p
  refine At2.walk hp hA wCalRet ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 4#64 from hm.regs .rdi (.lit 4) (by decide +kernel)]; decide)
      (hC.null (of_decide_eq_true (zE.symm.trans (by simpa only [SBool.eval, Bool.not_eq_false'] using hc.1)))))),
      trivial⟩
  have h32 : g 32 ≠ 0 := fun h0 => by
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval
        (calRet.envAt k g st.data) = false := by
      simpa only [SBool.eval, Bool.not_eq_true'] using hc.1
    exact absurd h0 (of_decide_eq_false (zE.symm.trans h1))
  obtain ⟨σ', hrt, hzr⟩ := hC.rt h32
  have hpc' : st'.pc = Host.addrOf (k + sz.i) := hpc
  have hW := edgeOk2_within ok_calRet
  refine .done _ (.inl ⟨_, At2.next hA hm hpc' ok_calRet (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (frame_cov (A := calRet) (B := sz) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
    ⟨⟨hm.df.trans hC.df, hC.mf, hC.none, hC.g31, hC.g30, hC.g36⟩, σ',
      [(g 32, 4 * nc)], rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt),
      .inr ⟨hC.nz, rfl, zeros_leaf he (more := []) rfl hA hm hW hrt (List.mem_singleton_self _)
        hzr⟩⟩⟩)

/-- **`sz`'s step**: `32 h` fits, to `mal`; the capacity overflow (`handle_error` with RDI zero) is
dead (`Entry1.hintsFit`). -/
theorem sz_step (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc h) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c sz (PSz c nc) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c mal (PMal c nc h) g' st') st := by
  have hS : PSz c nc g st.data := hA.p
  have hh : (sz.envAt k g st.data).load 2 96 8 = BitVec.ofNat 64 h :=
    h_load he he1 (more := []) rfl rfl hA
  have hfit := fitS_true (E := sz.envAt k g st.data) (x := .load 2 96 8) hh he1.hintsFit
  refine At2.walk hp hA wSz ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => absurd (hfit.symm.trans hc.1) (by decide),
      trivial⟩
  obtain ⟨σ', bl, hrt, hI⟩ := hS.rt
  have hpc' : st'.pc = Host.addrOf (k + mal.i) := hpc
  have hW := edgeOk2_within ok_sz
  exact .done _ ⟨_, At2.next hA hm hpc' ok_sz (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (frame_cov (A := sz) (B := mal) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
    ⟨⟨⟨hm.df.trans hS.df, hS.mf, hS.none, hS.g31, hS.g30, hS.g36⟩, σ', bl,
      rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt),
      idx_leaf he (more := []) rfl hA hm hW hrt (fun _ h => h) (by rfl) hI⟩, hh⟩⟩

/-- **`mal`'s step**: `h = 0`, the dangling buffer `8` of capacity `0`, to `hloop`; or `malloc(32 h)`'s
return at `malRet`. -/
theorem mal_step (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc h)
    (hmal : MallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c mal (PMal c nc h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c hloop (PHm c nc h) g' st') ∨
      ∃ g', AtC k c malRet (PMalRet c nc h) g' st') st := by
  have hM : PMal c nc h g st.data := hA.p
  obtain ⟨hk0, hk1⟩ := ok_mal
  obtain ⟨hrsp, hrdi⟩ := mal_call
  set E := mal.envAt k g st.data with hE
  obtain ⟨σ', bl, hrt, hI⟩ := hM.rt
  have h32 : h32S.eval E = BitVec.ofNat 64 (32 * h) := eval_h32 hM.g33 he1.hintsLt
  have hz := nzE (E := E) (x := h32S) h32 he1.hintsLt
  refine At2.walk hp hA wMal ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `h = 0`
    have h0 : 32 * h = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + hloop.i) := hpc
    have hW := edgeOk2_within hk0
    have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt)
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (frame_cov (A := mal) (B := hloop) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
      ⟨⟨hm.df.trans hM.df, hM.mf, hM.none, hM.g31, hM.g30, hM.g36⟩, hM.g33, σ', bl, [], hrt1,
        idx_leaf he (more := []) rfl hA hm hW hrt (fun _ h => h) (by rfl) hI,
        .inl ⟨by omega, rfl, rfl, rfl⟩⟩⟩)
  · -- `malloc(32 h)`
    have hnz : 32 * h ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hW := callOk2_within hk1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hreg0 := region0 (B := mal) (more := []) rfl hA
    have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrt1 : c.fr.RtNow σ' bl st1.data :=
      rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt)
    have hI1 : IdxOk nc g st1.data.dmem bl :=
      idx_leaf he (more := []) rfl hA hm hW hrt (fun _ h => h) (by rfl) hI
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hM.df
    have hdi : (reg st1.data .rdi).toNat = 32 * h := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi, h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he1.hintsLt]
    refine (At2.call (B := malRet) (P' := PMalRet c nc h) (H' := heap c) hA hm hpc (hmal σ')
      ⟨hpre, by rw [hdi]; omega, (by call_rule hdf1)⟩ rfl (σ := []) (res := [(.rax, 34)]) (resM := [])
      (p := 10) (lim := lim0) (clim := []) (cp := [])
      (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hk1 fun st2 hq => ?_).mono
      fun _ h => .inr ⟨_, h⟩
    obtain ⟨⟨σ'', hpost, hcase, hh⟩, hdf2⟩ := hq
    have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h => h.elim) hpost
      (E := E) (B := malRet) (g' := gC [] [(.rax, 34)] [] E st2.data) (p := 10) (clim := [])
      (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi => ⟨Fr.not_own_clean hrt1.own (p1_clean he rfl rfl hA hr) hi,
        fun h => hA.outer r b n hr (by simp [mal]) i hi (he.ok.scratch_out hrsp1 h), id⟩)
    refine ⟨hce, (fun x hx => by cases hx), fresh2_none (B := malRet) (p := 10) (by decide),
      (fun q hq => by cases hq), (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rw [List.append_nil] at ha
      exact (frame_cov (A := mal) (B := malRet) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl) a
        ha).elim .inl fun h => .inr (.inl h)
    · have h34 : gC [] [(.rax, 34)] [] E st2.data 34 = reg st2.data .rax := rfl
      have hidx : IdxOk nc (gC [] [(.rax, 34)] [] E st2.data) st2.data.dmem bl := by
        rcases hI1 with hI1 | ⟨h0, rfl, hzr⟩
        · exact .inl hI1
        · exact .inr ⟨h0, rfl, zeros_call he hrt1 hrsp1 hpost (List.mem_singleton_self _) hzr⟩
      refine ⟨⟨hdf2, hM.mf, hM.none, hM.g31, hM.g30, hM.g36⟩, hM.g33, by omega, fun h0 => hcase.elim (·.2.2) fun e => absurd h0 e.1, fun hne => ?_⟩
      rw [h34] at hne ⊢
      rcases hcase with ⟨h0, -⟩ | ⟨-, hH, -, hlive⟩
      · exact absurd h0 hne
      · rw [hdi] at hH hlive
        have hap : nc ≠ 0 → Apart (reg st2.data .rax) (32 * h) (g 32) (4 * nc) := fun hnc => by
          rcases hI1 with ⟨h0, -, -⟩ | ⟨-, rfl, -⟩
          · exact absurd h0 hnc
          · have hX : (g 32, 4 * nc) ∈ σ'.live := (hrt1.live _).mpr (.inl (List.mem_singleton_self _))
            exact apart_fresh (by omega) (by omega)
              (fun i hi => (hH.2.2 i hi).1.imp_right (·.resolve_right id))
              (fun i hi => ⟨hrt1.at'.2.1.1 _ hX i hi,
                (hrt1.handed _ (List.mem_singleton_self _)).1 i hi⟩)
        exact ⟨σ'', bl, Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh, hidx, hap⟩

/-- **`malRet`'s step**: null, `handle_error`'s stop; a block, to `hloop` with capacity `h`. -/
theorem malRet_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c malRet (PMalRet c nc h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c hloop (PHm c nc h) g' st') ∨
      AllocAbort st') st := by
  have hR : PMalRet c nc h g st.data := hA.p
  refine At2.walk hp hA wMalRet ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 8#64 from hm.regs .rdi (.lit 8) (by decide +kernel)]; decide)
      (hR.null (of_decide_eq_true (zE.symm.trans hc.1))))), fun st' ⟨hm, hc, hpc⟩ => ?_,
      trivial⟩
  have h34 : g 34 ≠ 0 := fun h0 => by
    have := zE.symm.trans hc.1
    exact absurd h0 (of_decide_eq_false this)
  obtain ⟨σ', bl, hrt, hI, hap⟩ := hR.rt h34
  have hpc' : st'.pc = Host.addrOf (k + hloop.i) := hpc
  have hW := edgeOk2_within ok_malRet
  refine .done _ (.inl ⟨_, At2.next hA hm hpc' ok_malRet (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (frame_cov (A := malRet) (B := hloop) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
    ⟨⟨hm.df.trans hR.df, hR.mf, hR.none, hR.g31, hR.g30, hR.g36⟩, hR.g33, σ', bl, [(g 34, 32 * h)],
      rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt),
      idx_leaf he (more := []) rfl hA hm hW hrt (fun b hb => List.mem_cons_of_mem _ hb) (by rfl) hI,
      .inr ⟨hR.hnz, hR.g33, rfl, hap⟩⟩⟩)

end

end ProverX64V3Clmul.Execute.ExecOnce
