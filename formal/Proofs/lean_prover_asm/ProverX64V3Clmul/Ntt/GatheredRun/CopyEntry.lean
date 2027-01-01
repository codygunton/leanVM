module

public import ProverX64V3Clmul.Ntt.GatheredRun.CopyRun
public import ProverX64V3Clmul.Ntt.GatheredRun.StreamEntry
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverX64V3Clmul.Ntt.GatheredRun.StreamEntry
public meta import ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the way to its two copies with `memcpy`

A pass whose stream byte is 0 takes this way. The code divides the group's words by the 64 words of a row, and these by
the 8 words of a line (`divl` twice), and takes the remainders off. Both are 0. Then it computes the address of the
block's first line in the window.

- `scratch_memcpy`: from 1180, after `run_layers`, to the end of the block (976).
- `stage_memcpy`: from 1207, after the first block's layers, to the end of the block (976).

`CopyPre` states the words that the way reads.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- The jumps of the two ways, each with its target. -/
def jtM : List (Nat × Nat) :=
  [(1182, 1225), (1208, 1244), (1230, 1537), (1234, 1263), (1241, 976), (1242, 1271), (1248, 1537), (1254, 1283),
    (1261, 976), (1262, 1291), (1270, 976), (1274, 1546), (1278, 1392), (1282, 1396), (1290, 976), (1294, 1546),
    (1298, 1455), (1302, 1459), (1401, 1407), (1464, 1471)]

/-- The cuts: the heads of the copies, the divisions, the panics, the streamed copies, the loops of a line that is
longer than a row. -/
def cutsM : List Nat :=
  [976, 1183, 1209, 1237, 1257, 1266, 1281, 1286, 1301, 1395, 1402, 1427, 1458, 1466, 1488, 1537, 1546]

/-- The state before a copy: the frame, and the pass, read-only. -/
def sEntryM : SState := initRo [1] [520, 193] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

sym_walk wMA1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1180 sEntryM

sym_walk wMB1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1207 sEntryM

sym_walk wMA2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1267 (afterDiv 0 1 wMA1.S1)

sym_walk wMB2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1287 (afterDiv 0 1 wMB1.S1)

sym_walk wMA3 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1396 (afterDiv 2 3 wMA2.S2)

sym_walk wMB3 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1459 (afterDiv 2 3 wMB2.S2)

/-- A row's words, and a line's. -/
def widthS : Sym := .load 1 144 8
def pieceS : Sym := .load 1 176 8

/-- What is left of `a` words after a division with the remainder `r`. -/
def restOf (a : Sym) (r : Nat) : Sym := .bin .sub .W64 a (.var r)

/-- The conditions of the way: a divisor is 0; the dividend and the divisor are below `2 ^ 32`; the divisor is above
what is left; the divisor is at most what is left. -/
def cZero (d : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 d d) (.lit 0)
def cLow (a d : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 a d) (.lit 32)) (.lit 0)
def cPast (a d : Sym) : SBool := .and (.not (.cmp .ult .W64 d a)) (.not (.cmp .eq .W64 d a))
def cFits (a d : Sym) : SBool := .or (.cmp .ult .W64 d a) (.cmp .eq .W64 d a)

/-- A leaf at a division of `a` by the register `r`, which holds `d`. -/
def divOkM (a d : Sym) (r : Reg64) (S : SState) : Bool :=
  decide (S.reg .rax = some (.un .trunc .W32 a)) && decide (S.reg .rdx = some (.lit 0)) && decide (S.reg r = some d)

/-- The offset of a block's first line in the window, in words, as the code computes it. -/
def blockS : Sym :=
  .bin .mul .W64 (.load 0 192 8)
    (.bin .sub .W64 (.bin .add .W64 (.load 0 88 8) (.bin .mul .W64 (.load 0 48 8) (.load 0 160 8))) (.load 0 184 8))

/-- **A leaf at the head of a copy**: `n` is the group's words, `w` the window's address, `i` the row's stride in words,
`oG` the offset of the group's address. -/
def headOkM (c : Copy) (n w i : Sym) (oG : Nat) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .r12 = some pieceS) &&
    decide (S.reg .r14 = some (.bin .mul .W64 pieceS (.lit 8))) &&
    decide (S.reg .rbp = some (.bin .shl .W64 (.load 1 184 8) (.lit 3))) &&
    decide (S.reg c.lR = some (restOf n 1)) &&
    decide (S.reg c.dR = some (.bin .add .W64 (.bin .add .W64 (.load 0 240 8) w) (.bin .mul .W64 blockS (.lit 8)))) &&
    decide (S.reg c.sR = some (.load 0 oG 8)) &&
    ProverX64V3Clmul.Runtime.wroteAt 0 120 8 (.bin .mul .W64 widthS (.lit 8)) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 128 8 widthS S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 c.oW 8 (restOf widthS 3) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 c.oI 8 (.bin .shl .W64 i (.lit 3)) S.mem &&
    ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(120, 128), (128, 136), (c.oW, c.oW + 8), (c.oI, c.oI + 8)] S.mem

/-- **What the way to a copy with `memcpy` reads**: the stream byte is 0; the group has `R` rows of 64 words, at `s`;
the six words that give the block's place, `v`; a row has 64 words, a line 8. -/
structure CopyPre (d : DataMem) (b pass s w base : BitVec 64) (oN oG R : Nat) (v : Nat → BitVec 64) : Prop where
  byte : d.get? (b + BitVec.ofNat 64 23) = some 0
  width : WordAt d (pass + BitVec.ofNat 64 144) 8 64
  piece : WordAt d (pass + BitVec.ofNat 64 176) 8 8
  words : WordAt d (b + BitVec.ofNat 64 oN) 8 (64 * R)
  group : WordAt d (b + BitVec.ofNat 64 oG) 8 s.toNat
  pass32 : WordAt d (b + BitVec.ofNat 64 32) 8 pass.toNat
  place : ∀ o ∈ [48, 88, 160, 184, 192, 240], WordAt d (b + BitVec.ofNat 64 o) 8 (v o).toNat
  base_eq : v 240 + w + v 192 * (v 88 + v 48 * v 160 - v 184) * 8#64 = base
  pos : 0 < R
  small : 64 * R < 2 ^ 32

/-- The environment of the way, with the results of the two divisions as variables 0 to 3. -/
def envM (b pass : BitVec 64) (R : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d [(b, 520), (pass, 193)]
      (fun j => if j = 0 then BitVec.ofNat 64 R else if j = 2 then 8#64 else 0#64) with roRegions := [1] }

end

public section

theorem wMA1_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1180 sEntryM =
    some [⟨[(cZero widthS, true), (cPlain, true)], wMA1.S0, .at 1537⟩,
      ⟨[(cLow (.load 0 104 8) widthS, true), (cZero widthS, false), (cPlain, true)], wMA1.S1, .at 1266⟩,
      ⟨[(cLow (.load 0 104 8) widthS, false), (cZero widthS, false), (cPlain, true)], wMA1.S2, .at 1237⟩,
      ⟨[(cPlain, false)], wMA1.S3, .at 1183⟩] := wMA1

theorem wMB1_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1207 sEntryM =
    some [⟨[(cZero widthS, true), (cPlain, true)], wMB1.S0, .at 1537⟩,
      ⟨[(cLow (.load 0 80 8) widthS, true), (cZero widthS, false), (cPlain, true)], wMB1.S1, .at 1286⟩,
      ⟨[(cLow (.load 0 80 8) widthS, false), (cZero widthS, false), (cPlain, true)], wMB1.S2, .at 1257⟩,
      ⟨[(cPlain, false)], wMB1.S3, .at 1209⟩] := wMB1

theorem wMA2_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1267 (afterDiv 0 1 wMA1.S1) =
    some [⟨[(cPast (restOf (.load 0 104 8) 1) widthS, true)], wMA2.S0, .at 976⟩,
      ⟨[(cZero pieceS, true), (cPast (restOf (.load 0 104 8) 1) widthS, false)], wMA2.S1, .at 1546⟩,
      ⟨[(cLow widthS pieceS, true), (cZero pieceS, false), (cPast (restOf (.load 0 104 8) 1) widthS, false)],
        wMA2.S2, .at 1395⟩,
      ⟨[(cLow widthS pieceS, false), (cZero pieceS, false), (cPast (restOf (.load 0 104 8) 1) widthS, false)],
        wMA2.S3, .at 1281⟩] := wMA2

theorem wMB2_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1287 (afterDiv 0 1 wMB1.S1) =
    some [⟨[(cPast (restOf (.load 0 80 8) 1) widthS, true)], wMB2.S0, .at 976⟩,
      ⟨[(cZero pieceS, true), (cPast (restOf (.load 0 80 8) 1) widthS, false)], wMB2.S1, .at 1546⟩,
      ⟨[(cLow widthS pieceS, true), (cZero pieceS, false), (cPast (restOf (.load 0 80 8) 1) widthS, false)],
        wMB2.S2, .at 1458⟩,
      ⟨[(cLow widthS pieceS, false), (cZero pieceS, false), (cPast (restOf (.load 0 80 8) 1) widthS, false)],
        wMB2.S3, .at 1301⟩] := wMB2

theorem wMA3_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1396 (afterDiv 2 3 wMA2.S2) =
    some [⟨[(cFits (restOf widthS 3) pieceS, true)], wMA3.S0, .at 1427⟩,
      ⟨[(cFits (restOf widthS 3) pieceS, false)], wMA3.S1, .at 1402⟩] := wMA3

theorem wMB3_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM 1459 (afterDiv 2 3 wMB2.S2) =
    some [⟨[(cFits (restOf widthS 3) pieceS, true)], wMB3.S0, .at 1488⟩,
      ⟨[(cFits (restOf widthS 3) pieceS, false)], wMB3.S1, .at 1466⟩] := wMB3

theorem wMA_div : divOkM (.load 0 104 8) widthS .rdi wMA1.S1 = true ∧ divOkM widthS pieceS .r12 wMA2.S2 = true := by
  decide +kernel

theorem wMB_div : divOkM (.load 0 80 8) widthS .r8 wMB1.S1 = true ∧ divOkM widthS pieceS .r12 wMB2.S2 = true := by
  decide +kernel

theorem wMA_head : headOkM copyA (.load 0 104 8) (.reg .r13) (.reg .rbp) 72 wMA3.S0 = true := by
  decide +kernel

theorem wMB_head : headOkM copyB (.load 0 80 8) (.load 0 176 8) (.load 0 24 8) 56 wMB3.S0 = true := by
  decide +kernel

theorem code_divM : ProverX64V3Clmul.Ntt.RunClosure0.code[1266]? = some (divDir .W32 .rdi) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[1286]? = some (divDir .W32 .r8) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[1395]? = some (divDir .W32 .r12) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[1458]? = some (divDir .W32 .r12) := by
  decide +kernel

/-! ## The conditions of a division without remainder -/

section
variable [Kraken.Labels] {env : Env} {a d : Sym} {n m r : Nat}

theorem cZero_eval (hd : d.eval env = BitVec.ofNat 64 n) (h0 : 0 < n) (hn : n < 2 ^ 64) :
    (cZero d).eval env = false := by
  show (low .W64 (BinOp.apply .and .W64 (d.eval env) (d.eval env)) == low .W64 (BitVec.ofNat 64 0)) = false
  rw [ProverAsm.Commit.X64.Absorb.and_self_apply, hd, low_W64, low_W64, beq_eq_false_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  omega

theorem cLow_eval (ha : a.eval env = BitVec.ofNat 64 m) (hd : d.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 32)
    (hn : n < 2 ^ 32) : (cLow a d).eval env = true := by
  show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (a.eval env) (d.eval env))
    (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true
  rw [ha, hd, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) (by omega)]
  exact decide_eq_true ⟨hm, hn⟩

/-- A remainder of 0 takes nothing off. -/
theorem restOf_eval (hr : env.vars r = 0#64) : (restOf a r).eval env = a.eval env := by
  show BinOp.apply .sub .W64 (a.eval env) (env.vars r) = _
  rw [hr]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.sub_zero _

theorem cFits_eval (ha : a.eval env = BitVec.ofNat 64 (n * m)) (hd : d.eval env = BitVec.ofNat 64 n) (h0 : 0 < n)
    (hm : 0 < m) (hn : n < 2 ^ 64) (hnm : n * m < 2 ^ 64) : (cFits a d).eval env = true :=
  (le_test h0 hn hnm hd ha).mpr hm

theorem cPast_eval (ha : a.eval env = BitVec.ofNat 64 (n * m)) (hd : d.eval env = BitVec.ofNat 64 n) (h0 : 0 < n)
    (hm : 0 < m) (hn : n < 2 ^ 64) (hnm : n * m < 2 ^ 64) : (cPast a d).eval env = false := by
  have h : ((low .W64 (d.eval env)).ult (low .W64 (a.eval env)) || low .W64 (d.eval env) == low .W64 (a.eval env)) =
      true := (le_test h0 hn hnm hd ha).mpr hm
  show (!((low .W64 (d.eval env)).ult (low .W64 (a.eval env))) && !(low .W64 (d.eval env) == low .W64 (a.eval env))) =
    false
  rw [← Bool.not_or, h]
  rfl

end

section
variable [Host] {k : Nat} {b pass s w base : BitVec 64} {oN oG R I J S : Nat} {v : Nat → BitVec 64} {rt : Runtime}
  {Stk Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- **A division of the way**, from its state `Sd` to the state after it. -/
theorem div_step (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {env : Env} {a d : Sym}
    {r : Reg64} {Sd : SState} {dv m n i j : Nat}
    (hc : ProverX64V3Clmul.Ntt.RunClosure0.code[dv]? = some (divDir .W32 r))
    (hS : divOkM a d r Sd = true) (ha : a.eval env = BitVec.ofNat 64 m) (hd : d.eval env = BitVec.ofNat 64 n)
    (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) (h0 : 0 < n) (hi : env.vars i = BitVec.ofNat 64 (m / n))
    (hj : env.vars j = BitVec.ofNat 64 (m % n)) {s1 : MachineState} (hpc : s1.pc = Host.addrOf (k + dv))
    (hM : Match env Sd s1.data) : Eventually (step1Acc Rd Wr Host.exe)
      (fun s2 => s2.pc = Host.addrOf (k + dv + 1) ∧ Match env (afterDiv i j Sd) s2.data) s1 := by
  simp only [divOkM, Bool.and_eq_true] at hS
  obtain ⟨⟨gax, gdx⟩, gr⟩ := hS
  have hax : reg s1.data .rax = BitVec.ofNat 64 m := by
    refine (hM.regs .rax _ (of_decide_eq_true gax)).trans ?_
    show UnOp.apply .trunc .W32 (a.eval env) = _
    rw [ha]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply hm
  have hr : reg s1.data r = BitVec.ofNat 64 n := (hM.regs r _ (of_decide_eq_true gr)).trans hd
  have hdx : reg s1.data .rdx = BitVec.ofNat 64 0 := hM.regs .rdx _ (of_decide_eq_true gdx)
  obtain ⟨hq, hrm⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat hm hn
  obtain ⟨d1, pc1⟩ := s1
  simp only at hpc
  subst hpc
  refine step_divAcc (Rd := Rd) (Wr := Wr) (Or.inl rfl) (r := r) (i := i) (j := j)
    (NativeRustcX64.Sym.Cfg.placed_infix hk hc) hM (by rw [show d1.regs.get64 .rdx = _ from hdx]; decide)
    (by rw [show d1.regs.get64 r = _ from hr]; exact ProverAsm.Commit.X64.Absorb.low32_ne hn h0)
    (by rw [show d1.regs.get64 .rax = _ from hax, show d1.regs.get64 r = _ from hr, hq]; exact hi)
    (by rw [show d1.regs.get64 .rax = _ from hax, show d1.regs.get64 r = _ from hr, hrm]; exact hj)

/-- The environment of the copies' entries is well formed. -/
theorem entry_wf (E : CopyEnv st.data.dmem (lineDst base I J) s pass b R J S Stk Rd Wr) :
    (envM b pass R st.data).WFRo := by
  have hb := E.high
  refine Env.wf_of_ro ⟨⟨fun j hj => ?_, hb⟩, ⟨E.lines.pmap, E.lines.pnw⟩, trivial⟩
    fun r r' x x' m m' hr hne g1 g2 => ?_
  · show (st.data.dmem.get? (b + BitVec.ofNat 64 j)).isSome
    rw [frame_shift b S j]
    exact E.smap _ (by omega)
  · have h3 : r < 2 := (List.getElem?_eq_some_iff.mp g1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp g2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases g1
      cases g2
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
      refine E.src _ (.inr (ProverAsm.Runtime.inRange_ofLt hj)) (E.stk _ ?_)
      have hlt : (pass + BitVec.ofNat 64 j - b).toNat < 520 := hin
      rw [← BarFix.at_off b (pass + BitVec.ofNat 64 j)]
      exact stk_frame b S hlt

/-- A slice's words are 64 and 8 where the entry reads them, and 0 where it reads its flag. -/
theorem entry_consts {d : DataMem} (P : CopyPre d b pass s w base oN oG R v) {m : MachineData}
    (hd : m.dmem = d) : widthS.eval (envM b pass R m) = BitVec.ofNat 64 64 ∧
      pieceS.eval (envM b pass R m) = BitVec.ofNat 64 8 ∧
      (Sym.load 0 oN 8).eval (envM b pass R m) = BitVec.ofNat 64 (64 * R) ∧
      cPlain.eval (envM b pass R m) = true := by
  subst hd
  refine ⟨ProverX64V3Clmul.Trace.eval_load P.width, ProverX64V3Clmul.Trace.eval_load P.piece,
    ProverX64V3Clmul.Trace.eval_load P.words, ?_⟩
  have vB : (envM b pass R m).load 0 23 1 = BitVec.ofNat 64 0 := by
    refine ProverX64V3Clmul.Trace.eval_load (wordAt_of_digits (by decide) fun j hj => ?_)
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact P.byte
  show (low .W8 ((envM b pass R m).load 0 23 1) == low .W8 (BitVec.ofNat 64 0)) = true
  rw [vB]
  decide

/-- **The address that the entry computes** for the block's first line. -/
theorem entry_base {d : MachineData} {wS : Sym} (P : CopyPre d.dmem b pass s w base oN oG R v)
    (hws : wS.eval (envM b pass R d) = w) :
    (Sym.bin .add .W64 (.bin .add .W64 (.load 0 240 8) wS) (.bin .mul .W64 blockS (.lit 8))).eval (envM b pass R d) =
      base := by
  have load : ∀ o ∈ [48, 88, 160, 184, 192, 240], (envM b pass R d).load 0 o 8 = v o := fun o ho => by
    have e : (envM b pass R d).load 0 o 8 = BitVec.ofNat 64 (v o).toNat :=
      ProverX64V3Clmul.Trace.eval_load (P.place o ho)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 ((envM b pass R d).load 0 240 8) (wS.eval (envM b pass R d)))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((envM b pass R d).load 0 192 8) (BinOp.apply .sub .W64
      (BinOp.apply .add .W64 ((envM b pass R d).load 0 88 8) (BinOp.apply .mul .W64 ((envM b pass R d).load 0 48 8)
        ((envM b pass R d).load 0 160 8))) ((envM b pass R d).load 0 184 8))) (BitVec.ofNat 64 8)) = _
  rw [load 240 (by decide), load 192 (by decide), load 88 (by decide), load 48 (by decide), load 160 (by decide),
    load 184 (by decide), hws]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact P.base_eq

omit [Host] in
/-- The slots that the entry writes. -/
theorem entry_off {c : Copy} (hc : c = copyA ∨ c = copyB) : ∀ o ∈ [120, 128, c.oW, c.oI],
    o ∈ [24, 40, 48, 96, 120, 128, 136] ∧ o + 8 ≤ 520 ∧ (o + 8 ≤ 32 ∨ 40 ≤ o) := by
  rcases hc with rfl | rfl <;> decide

/-- A value times 8. -/
theorem mul8_eval {env : Env} {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .mul .W64 x (.lit 8)).eval env = BitVec.ofNat 64 (n * 8) := by
  show BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 8) = _
  rw [hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

/-- The entry writes its slots only, and keeps the pass's address. -/
theorem entry_mem {c : Copy} (hc : c = copyA ∨ c = copyB) {Sh : SState} {n wS iS : Sym}
    (ok : headOkM c n wS iS oG Sh = true) {d m : MachineData} {dst : Nat → BitVec 64}
    (E : CopyEnv d.dmem dst s pass b R J S Stk Rd Wr) (hwf : (envM b pass R d).WFRo)
    (hm : Match (envM b pass R d) Sh m) : SameOutside d.dmem m.dmem (CopyMem b S) ∧
      ∀ j < 8, m.dmem.get? (b + BitVec.ofNat 64 (32 + j)) = d.dmem.get? (b + BitVec.ofNat 64 (32 + j)) := by
  have p1 := entry_off hc 120 (by simp)
  have p2 := entry_off hc 128 (by simp)
  have p3 := entry_off hc c.oW (by simp)
  have p4 := entry_off hc c.oI (by simp)
  simp only [headOkM, Bool.and_eq_true] at ok
  obtain ⟨⟨-, gw⟩, gm⟩ := ok
  have hb0 : (envM b pass R d).regions[0]? = some (b, 520) := rfl
  refine ⟨E.slots hm hwf hb0 gw gm fun ab hab => ?_, fun j hj => keep_byte hm hb0 gm (by omega) fun ab hab => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl
    · exact ⟨p1.1, p1.2.1, rfl⟩
    · exact ⟨p2.1, p2.2.1, rfl⟩
    · exact ⟨p3.1, p3.2.1, rfl⟩
    · exact ⟨p4.1, p4.2.1, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The words that the entry leaves for the copy. -/
theorem entry_words {c : Copy} (hc : c = copyA ∨ c = copyB) {Sh : SState} {n wS iS : Sym}
    (ok : headOkM c n wS iS oG Sh = true) {d m : MachineData} (hm : Match (envM b pass R d) Sh m)
    (his : iS.eval (envM b pass R d) = BitVec.ofNat 64 I)
    (vW : widthS.eval (envM b pass R d) = BitVec.ofNat 64 64)
    (vr3 : (restOf widthS 3).eval (envM b pass R d) = BitVec.ofNat 64 (8 * 8))
    (h32 : WordAt m.dmem (b + BitVec.ofNat 64 32) 8 pass.toNat) :
    ∀ x ∈ copyWords c pass I, WordAt m.dmem (b + BitVec.ofNat 64 x.1) 8 x.2.toNat := fun x hx => by
  have p3 := entry_off hc c.oW (by simp)
  have p4 := entry_off hc c.oI (by simp)
  simp only [headOkM, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨-, g8⟩, g9⟩, g10⟩, g11⟩, -⟩, -⟩ := ok
  have hb0 : (envM b pass R d).regions[0]? = some (b, 520) := rfl
  simp only [copyWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact h32
  · exact wrote_word hm hb0 (by decide) g8 (mul8_eval vW)
  · exact wrote_word hm hb0 (by decide) g9 vW
  · exact wrote_word hm hb0 p3.2.1 g10 vr3
  · exact wrote_word hm hb0 p4.2.1 g11 (ProverX64V3Clmul.Ntt.Transpose.shl3_eval his)

/-- **The row that the entry hands to the copy.** -/
theorem entry_row {c : Copy} (hc : c = copyA ∨ c = copyB) {Sh : SState} {wS iS : Sym}
    (ok : headOkM c (.load 0 oN 8) wS iS oG Sh = true) {d m : MachineData}
    (E : CopyEnv d.dmem (lineDst base I J) s pass b R J S Stk Rd Wr)
    (P : CopyPre d.dmem b pass s w base oN oG R v) (hws : wS.eval (envM b pass R d) = w)
    (his : iS.eval (envM b pass R d) = BitVec.ofNat 64 I) (hdf : d.df = false) (hwf : (envM b pass R d).WFRo)
    (vW : widthS.eval (envM b pass R d) = BitVec.ofNat 64 64) (vP : pieceS.eval (envM b pass R d) = BitVec.ofNat 64 8)
    (vr1 : (restOf (.load 0 oN 8) 1).eval (envM b pass R d) = BitVec.ofNat 64 (64 * R))
    (vr3 : (restOf widthS 3).eval (envM b pass R d) = BitVec.ofNat 64 (8 * 8)) (hm : Match (envM b pass R d) Sh m) :
    CRow c d.dmem (lineDst base I J) s pass base b R I J S 0 m := by
  obtain ⟨hs, h32⟩ := entry_mem hc ok E hwf hm
  have hw := entry_words hc ok hm his vW vr3 (P.pass32.of_agree fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h32 j hj)
  have hJ : (Sym.load 1 184 8).eval (envM b pass R d) = BitVec.ofNat 64 J :=
    ProverX64V3Clmul.Trace.eval_load E.lines.stride
  have hsg : (Sym.load 0 oG 8).eval (envM b pass R d) = s := by
    have e : (Sym.load 0 oG 8).eval (envM b pass R d) = BitVec.ofNat 64 s.toNat :=
      ProverX64V3Clmul.Trace.eval_load P.group
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' s
  simp only [headOkM, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ok
  refine ⟨hm.regs .rsp _ (of_decide_eq_true g1), ?_, ?_, (hm.regs _ _ (of_decide_eq_true g5)).trans vr1,
    (hm.regs .rbp _ (of_decide_eq_true g4)).trans (ProverX64V3Clmul.Ntt.Transpose.shl3_eval hJ),
    (hm.regs .r12 _ (of_decide_eq_true g2)).trans vP, (hm.regs .r14 _ (of_decide_eq_true g3)).trans (mul8_eval vP),
    hm.df.trans hdf, hw, fun _ h' => absurd h' (Nat.not_lt_zero _), fun q hq => hs q fun h' => hq (.inr h'),
    hm.kept_ro hwf⟩
  · refine ((hm.regs _ _ (of_decide_eq_true g6)).trans (entry_base P hws)).trans ?_
    rw [Nat.zero_mul, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · exact ((hm.regs _ _ (of_decide_eq_true g7)).trans hsg).trans (BitVec.add_zero s).symm

/-- **The way to a copy**, to its first row. The other leaves have no run. -/
theorem copy_entry {c : Copy} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hc : c = copyA ∨ c = copyB) {i0 dv dv2 e1 e2 e3 e4 e5 e6 e7 : Nat} {S0 Sd S2 S3 T0 T1 Se T3 Sh U1 : SState}
    {r1 : Reg64} {wS iS : Sym}
    (hw1 : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM i0 sEntryM =
      some [⟨[(cZero widthS, true), (cPlain, true)], S0, .at e1⟩,
        ⟨[(cLow (.load 0 oN 8) widthS, true), (cZero widthS, false), (cPlain, true)], Sd, .at dv⟩,
        ⟨[(cLow (.load 0 oN 8) widthS, false), (cZero widthS, false), (cPlain, true)], S2, .at e2⟩,
        ⟨[(cPlain, false)], S3, .at e3⟩])
    (hw2 : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM (dv + 1) (afterDiv 0 1 Sd) =
      some [⟨[(cPast (restOf (.load 0 oN 8) 1) widthS, true)], T0, .at e4⟩,
        ⟨[(cZero pieceS, true), (cPast (restOf (.load 0 oN 8) 1) widthS, false)], T1, .at e5⟩,
        ⟨[(cLow widthS pieceS, true), (cZero pieceS, false), (cPast (restOf (.load 0 oN 8) 1) widthS, false)],
          Se, .at dv2⟩,
        ⟨[(cLow widthS pieceS, false), (cZero pieceS, false), (cPast (restOf (.load 0 oN 8) 1) widthS, false)],
          T3, .at e6⟩])
    (hw3 : run ProverX64V3Clmul.Ntt.RunClosure0.code jtM cutsM (dv2 + 1) (afterDiv 2 3 Se) =
      some [⟨[(cFits (restOf widthS 3) pieceS, true)], Sh, .at c.head⟩,
        ⟨[(cFits (restOf widthS 3) pieceS, false)], U1, .at e7⟩])
    (hd1 : ProverX64V3Clmul.Ntt.RunClosure0.code[dv]? = some (divDir .W32 r1))
    (hd2 : ProverX64V3Clmul.Ntt.RunClosure0.code[dv2]? = some (divDir .W32 .r12))
    (ok1 : divOkM (.load 0 oN 8) widthS r1 Sd = true) (ok2 : divOkM widthS pieceS .r12 Se = true)
    (ok3 : headOkM c (.load 0 oN 8) wS iS oG Sh = true)
    (E : CopyEnv st.data.dmem (lineDst base I J) s pass b R J S Stk Rd Wr)
    (P : CopyPre st.data.dmem b pass s w base oN oG R v) (hws : wS.eval (envM b pass R st.data) = w)
    (his : iS.eval (envM b pass R st.data) = BitVec.ofNat 64 I) (hpc : st.pc = Host.addrOf (k + i0))
    (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass) (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => s'.pc = Host.addrOf (k + c.head) ∧
      CRow c st.data.dmem (lineDst base I J) s pass base b R I J S 0 s'.data) st := by
  have hpos := P.pos
  have hsm := P.small
  -- the environment
  have hwf := entry_wf E
  have hRd : ∀ (r : Nat) (x : BitVec 64) (m : Nat), (envM b pass R st.data).regions[r]? = some (x, m) → ∀ j < m,
      Rd (x + BitVec.ofNat 64 j) := fun r x m hr j hj => by
    rcases r with _ | _ | r
    · cases hr
      exact (E.sacc _ (E.stk _ (stk_frame b S hj))).1
    · cases hr
      exact E.lines.read _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hj)))
    · simp [envM, Env.ofMachine] at hr
  have hWr : ∀ (r : Nat) (x : BitVec 64) (m : Nat), (envM b pass R st.data).regions[r]? = some (x, m) →
      r ∉ (envM b pass R st.data).roRegions → ∀ j < m, Wr (x + BitVec.ofNat 64 j) := fun r x m hr hro j hj => by
    rcases r with _ | _ | r
    · cases hr
      exact (E.sacc _ (E.stk _ (stk_frame b S hj))).2
    · exact absurd List.mem_cons_self hro
    · simp [envM, Env.ofMachine] at hr
  have hm0 : Match (envM b pass R st.data) sEntryM st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, ?_, trivial⟩ trivial trivial trivial
    show reg st.data .r15 = pass + BitVec.ofInt 64 0
    rw [h15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  -- the values
  obtain ⟨vW, vP, vN, t1⟩ := entry_consts (m := st.data) P rfl
  have vr1 : (restOf (.load 0 oN 8) 1).eval (envM b pass R st.data) = BitVec.ofNat 64 (64 * R) :=
    (restOf_eval (env := envM b pass R st.data) (r := 1) rfl).trans vN
  have vr3 : (restOf widthS 3).eval (envM b pass R st.data) = BitVec.ofNat 64 (8 * 8) :=
    (restOf_eval (env := envM b pass R st.data) (r := 3) rfl).trans vW
  have t2 := cZero_eval vW (by decide) (by decide)
  have t3 := cLow_eval vN vW hsm (by decide)
  have t4 := cPast_eval vr1 vW (by decide) hpos (by decide) (by omega)
  have t5 := cZero_eval vP (by decide) (by decide)
  have t6 := cLow_eval vW vP (by decide) (by decide)
  have t7 := cFits_eval vr3 vP (by decide) (by decide) (by decide) (by decide)
  refine walk_thenAcc hk hw1 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (t2.symm.trans hcs.1) Bool.false_ne_true
  · -- the first division
    rintro s1 ⟨hm1, -, hpc1⟩
    refine (div_step hk hd1 ok1 vN vW hsm (by decide) (by decide) (i := 0) (j := 1)
      (by rw [Nat.mul_div_cancel_left R (by decide)]; rfl) (by rw [Nat.mul_mod_right]; rfl) hpc1 hm1).bindR
      fun s2 ⟨hpc2, hm2⟩ => ?_
    refine walk_thenAcc hk hw2 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro s' ⟨-, hcs, -⟩
      exact absurd (t4.symm.trans hcs.1) Bool.false_ne_true
    · rintro s' ⟨-, hcs, -⟩
      exact absurd (t5.symm.trans hcs.1) Bool.false_ne_true
    · -- the second division
      rintro s3 ⟨hm3, -, hpc3⟩
      refine (div_step hk hd2 ok2 vW vP (by decide) (by decide) (by decide) (i := 2) (j := 3) rfl rfl hpc3 hm3).bindR
        fun s4 ⟨hpc4, hm4⟩ => ?_
      refine walk_thenAcc hk hw3 hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc4 hm4 ⟨?_, ?_, trivial⟩
      · intro s' hs
        exact .done _ ⟨hs.2.2, entry_row hc ok3 E P hws his hdf hwf vW vP vr1 vr3 hs.1⟩
      · rintro s' ⟨-, hcs, -⟩
        exact absurd (hcs.1.symm.trans t7) Bool.false_ne_true
    · rintro s' ⟨-, hcs, -⟩
      exact absurd (hcs.1.symm.trans t6) Bool.false_ne_true
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (hcs.1.symm.trans t3) Bool.false_ne_true
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (hcs.1.symm.trans t1) Bool.false_ne_true

/-- **The copy from the scratch with `memcpy`**, from 1180: the window's words at R13, the stride in RBP. -/
theorem scratch_memcpy (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : CopyEnv st.data.dmem (lineDst base I J) s pass b R J S Stk Rd Wr)
    (P : CopyPre st.data.dmem b pass s w base 104 72 R v) (hpc : st.pc = Host.addrOf (k + 1180))
    (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass) (hdf : st.data.df = false)
    (h13 : reg st.data .r13 = w) (hbp : reg st.data .rbp = BitVec.ofNat 64 I) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr)
      (BlockOut k st.data.dmem (lineDst base I J) s pass (b + 8#64) R (CopyMem b S)) st := by
  have hpos := P.pos
  have hsm := P.small
  refine (toRun (copy_entry hk (.inl rfl) wMA1_run wMA2_run wMA3_run code_divM.1 code_divM.2.2.1 wMA_div.1 wMA_div.2
    wMA_head E P h13 hbp hpc hsp h15 hdf)).bindR fun s' ⟨hpc', A⟩ => ?_
  exact copy_rows hS hk codeA E (by omega) (R - 1) 0 s' (by omega) hpc' A

/-- **The copy from the stage with `memcpy`**, from 1207: the window's words in the frame at 176, the stride at 24. -/
theorem stage_memcpy (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : CopyEnv st.data.dmem (lineDst base I J) s pass b R J S Stk Rd Wr)
    (P : CopyPre st.data.dmem b pass s w base 80 56 R v) (hpc : st.pc = Host.addrOf (k + 1207))
    (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass) (hdf : st.data.df = false)
    (hw : WordAt st.data.dmem (b + BitVec.ofNat 64 176) 8 w.toNat)
    (hI : WordAt st.data.dmem (b + BitVec.ofNat 64 24) 8 I) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr)
      (BlockOut k st.data.dmem (lineDst base I J) s pass (b + 8#64) R (CopyMem b S)) st := by
  have hpos := P.pos
  have hsm := P.small
  refine (toRun (copy_entry hk (.inr rfl) wMB1_run wMB2_run wMB3_run code_divM.2.1 code_divM.2.2.2 wMB_div.1 wMB_div.2
    wMB_head E P ((ProverX64V3Clmul.Trace.eval_load hw).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _))
    (ProverX64V3Clmul.Trace.eval_load hI) hpc hsp h15 hdf)).bindR fun s' ⟨hpc', A⟩ => ?_
  exact copy_rows hS hk codeB E (by omega) (R - 1) 0 s' (by omega) hpc' A

end

end

#guard_axioms scratch_memcpy
#guard_axioms stage_memcpy

end ProverX64V3Clmul.Ntt.GatheredRun
