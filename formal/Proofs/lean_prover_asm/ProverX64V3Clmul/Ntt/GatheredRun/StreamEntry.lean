module

public import ProverX64V3Clmul.Ntt.GatheredRun.StreamCopy
public import Elf.X64.Sym.Div
public import ProverAsm.Commit.X64.Keep.PlanArith
public meta import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the way to its two streamed copies

Before a streamed copy the code tests the stream byte, the alignment word of the group, and the pass's row of 64 words.
It divides the group's lines by the 8 lines of a row (`divl`), and takes the remainder off. The remainder is 0.

- `scratch_copy`: from 1180, after `run_layers`, to the end of the block (976).
- `stage_copy`: from 1207, after the first block's layers, to the end of the block (976).

`StreamPre` states the words that the way reads. The frame starts at `b`, and `oa`, `on`, `os` are the offsets of the
group's alignment word, of its number of lines and of its address.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of the two ways, each with its target. -/
def jtE : List (Nat × Nat) :=
  [(1182, 1225), (1184, 1532), (1187, 1541), (1193, 1303), (1200, 976), (1201, 1311), (1310, 976), (1208, 1244),
    (1210, 1532), (1213, 1541), (1219, 1348), (1223, 1352), (1357, 976)]

/-- The cuts: the ends of the ways, the divisions, the panics and the copies that do not stream. -/
def cutsE : List Nat := [976, 1196, 1222, 1225, 1244, 1306, 1319, 1351, 1365, 1532, 1541]

/-- The state before a copy: the frame and the pass, both read-only. -/
def sEntry : SState := initRo [0, 1] [520, 193] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

sym_walk wA1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1180 sEntry

sym_walk wB1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1207 sEntry

sym_walk wA2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1307 (afterDiv 0 1 wA1.S3)

sym_walk wB2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1352 (afterDiv 0 1 wB1.S3)

/-- The lines of a row, 8: the row's words by 8. -/
def rowLinesS : Sym := .bin .shr .W64 (.load 1 144 8) (.lit 3)

/-- The conditions of the way: the pass does not stream; the group is off its alignment; a row has no line; the group's
lines are below `2 ^ 32`; a row has more lines than the group. -/
def cPlain : SBool := .cmp .eq .W8 (.load 0 23 1) (.lit 0)
def cOff (oa : Nat) : SBool := .not (.cmp .eq .W64 (.load 0 oa 8) (.lit 0))
def cNoLines : SBool := .cmp .eq .W64 rowLinesS (.lit 0)
def cSmall (on : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.load 0 on 8) rowLinesS) (.lit 2305843004918726656)) (.lit 0)
def cShort (on : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 rowLinesS (.bin .sub .W64 (.load 0 on 8) (.var 1))))
    (.not (.cmp .eq .W64 rowLinesS (.bin .sub .W64 (.load 0 on 8) (.var 1))))

/-- **A leaf at a division**, `on` the offset of the group's number of lines. -/
def divOk (on : Nat) (S : SState) : Bool :=
  decide (S.reg .rax = some (.un .trunc .W32 (.load 0 on 8))) && decide (S.reg .rdx = some (.lit 0)) &&
    decide (S.reg .rcx = some rowLinesS)

/-- **A leaf at the head of a copy**: `base` is the address in the window, `os` the offset of the group's address. -/
def headOk (on os : Nat) (base : Sym) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .r15 = some (.ptr 1 0)) &&
    decide (S.reg .rcx = some rowLinesS) && decide (S.reg .rsi = some (.bin .shl .W64 rowLinesS (.lit 6))) &&
    decide (S.reg .rdx = some (.bin .add .W64 base (.bin .mul .W64 (.load 0 40 8) (.lit 8)))) &&
    decide (S.reg .rdi = some (.load 0 os 8)) && decide (S.reg .r8 = some (.lit 0)) &&
    decide (S.reg .rax = some (.bin .sub .W64 (.load 0 on 8) (.var 1))) && ProverX64V3Clmul.Trace.writesIn [] S

/-- **What the way to a copy reads**: the stream byte is 1; the group has `R` rows of 8 lines, at `s`, on its alignment;
the part of the window starts at its word `o`; a row has 64 words. -/
structure StreamPre (d : DataMem) (b pass s : BitVec 64) (oa on os o R : Nat) : Prop where
  bnw : NoWrap b 520
  bmap : Mapped d b 520
  pnw : NoWrap pass 193
  pmap : Mapped d pass 193
  byte : d.get? (b + BitVec.ofNat 64 23) = some 1
  align : WordAt d (b + BitVec.ofNat 64 oa) 8 0
  lines : WordAt d (b + BitVec.ofNat 64 on) 8 (8 * R)
  group : WordAt d (b + BitVec.ofNat 64 os) 8 s.toNat
  word : WordAt d (b + BitVec.ofNat 64 40) 8 o
  width : WordAt d (pass + BitVec.ofNat 64 144) 8 64
  pos : 0 < R
  small : 8 * R < 2 ^ 32

/-- The environment of the way, with the division's results as variables 0 and 1. -/
def envE (b pass : BitVec 64) (R : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d [(b, 520), (pass, 193)] (fun j => if j = 0 then BitVec.ofNat 64 R else 0#64) with
    roRegions := [0, 1] }

end

public section

theorem wA1_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1180 sEntry =
    some [⟨[(cPlain, true)], wA1.S0, .at 1225⟩, ⟨[(cOff 440, true), (cPlain, false)], wA1.S1, .at 1532⟩,
      ⟨[(cNoLines, true), (cOff 440, false), (cPlain, false)], wA1.S2, .at 1541⟩,
      ⟨[(cSmall 424, true), (cNoLines, false), (cOff 440, false), (cPlain, false)], wA1.S3, .at 1306⟩,
      ⟨[(cSmall 424, false), (cNoLines, false), (cOff 440, false), (cPlain, false)], wA1.S4, .at 1196⟩] := wA1

theorem wB1_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1207 sEntry =
    some [⟨[(cPlain, true)], wB1.S0, .at 1244⟩, ⟨[(cOff 432, true), (cPlain, false)], wB1.S1, .at 1532⟩,
      ⟨[(cNoLines, true), (cOff 432, false), (cPlain, false)], wB1.S2, .at 1541⟩,
      ⟨[(cSmall 416, true), (cNoLines, false), (cOff 432, false), (cPlain, false)], wB1.S3, .at 1351⟩,
      ⟨[(cSmall 416, false), (cNoLines, false), (cOff 432, false), (cPlain, false)], wB1.S4, .at 1222⟩] := wB1

theorem wA2_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1307 (afterDiv 0 1 wA1.S3) =
    some [⟨[(cShort 424, true)], wA2.S0, .at 976⟩, ⟨[(cShort 424, false)], wA2.S1, .at 1319⟩] := wA2

theorem wB2_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE 1352 (afterDiv 0 1 wB1.S3) =
    some [⟨[(cShort 416, true)], wB2.S0, .at 976⟩, ⟨[(cShort 416, false)], wB2.S1, .at 1365⟩] := wB2

theorem wA1_ok : divOk 424 wA1.S3 = true := by
  decide +kernel

theorem wB1_ok : divOk 416 wB1.S3 = true := by
  decide +kernel

theorem wA2_ok : headOk 424 72 (.reg .r13) wA2.S1 = true ∧ wA2.S1.reg .r11 = some (.reg .rbp) := by
  decide +kernel

theorem wB2_ok : headOk 416 56 (.load 0 176 8) wB2.S1 = true := by
  decide +kernel

theorem code_divs : ProverX64V3Clmul.Ntt.RunClosure0.code[1306]? = some (divDir .W32 .rcx) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[1351]? = some (divDir .W32 .rcx) := by
  decide +kernel

/-- A number below `2 ^ 32` has none of the bits that the code tests. -/
theorem and_mask {n : Nat} (hn : n < 2 ^ 32) : n &&& 2305843004918726656 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : i < 32
  · rw [(by decide : ∀ i < 32, Nat.testBit 2305843004918726656 i = false) i h, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

section
variable [Host] {k : Nat} {b pass s : BitVec 64} {oa on os o R : Nat} {dst : Nat → BitVec 64}
  {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- **The values that the way reads.** -/
theorem StreamPre.vals (P : StreamPre st.data.dmem b pass s oa on os o R) :
    (envE b pass R st.data).load 0 23 1 = 1#64 ∧ (envE b pass R st.data).load 0 oa 8 = 0#64 ∧
      (envE b pass R st.data).load 0 on 8 = BitVec.ofNat 64 (8 * R) ∧ (envE b pass R st.data).load 0 os 8 = s ∧
      (envE b pass R st.data).load 0 40 8 = BitVec.ofNat 64 o ∧
      rowLinesS.eval (envE b pass R st.data) = BitVec.ofNat 64 8 := by
  refine ⟨?_, ProverX64V3Clmul.Trace.eval_load P.align, ProverX64V3Clmul.Trace.eval_load P.lines,
    (ProverX64V3Clmul.Trace.eval_load P.group).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _),
    ProverX64V3Clmul.Trace.eval_load P.word,
    shr3_eval (n := 64) (ProverX64V3Clmul.Trace.eval_load P.width) (by decide)⟩
  refine ProverX64V3Clmul.Trace.eval_load (v := 1) (wordAt_of_digits (by decide) fun i hi => ?_)
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact P.byte

omit [Host] in
theorem StreamPre.wf (P : StreamPre st.data.dmem b pass s oa on os o R) : (envE b pass R st.data).WFRo := by
  refine Env.wf_of_ro ⟨⟨P.bmap, P.bnw⟩, ⟨P.pmap, P.pnw⟩, trivial⟩ fun r r' x x' m m' hr hne h1 _ => ?_
  have h2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  refine absurd ?_ hr
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

omit [Host] in
/-- The accesses of a walk of the way. -/
theorem entry_acc (hRd : ∀ q, InRange b 520 q ∨ InRange pass 193 q → Rd q) :
    (∀ (r : Nat) (x : BitVec 64) (m : Nat), (envE b pass R st.data).regions[r]? = some (x, m) → ∀ i < m,
      Rd (x + BitVec.ofNat 64 i)) ∧
    (∀ (r : Nat) (x : BitVec 64) (m : Nat), (envE b pass R st.data).regions[r]? = some (x, m) →
      r ∉ (envE b pass R st.data).roRegions → ∀ i < m, Wr (x + BitVec.ofNat 64 i)) := by
  refine ⟨fun r x m hb i hi => ?_, fun r x m hb hr i hi => ?_⟩
  · rcases r with _ | _ | r
    · cases hb
      exact hRd _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact hRd _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))
    · simp [envE, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · simp [envE, Env.ofMachine] at hb

/-- **The way to a copy**, to its first row. The other leaves have no run. -/
theorem entry_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    {i0 e1 e2 e3 dv e5 e6 head : Nat} {S0 S1 S2 Sd S4 T0 Sh : SState} {bs : Sym} {base : BitVec 64}
    (hw1 : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE i0 sEntry =
      some [⟨[(cPlain, true)], S0, .at e1⟩, ⟨[(cOff oa, true), (cPlain, false)], S1, .at e2⟩,
        ⟨[(cNoLines, true), (cOff oa, false), (cPlain, false)], S2, .at e3⟩,
        ⟨[(cSmall on, true), (cNoLines, false), (cOff oa, false), (cPlain, false)], Sd, .at dv⟩,
        ⟨[(cSmall on, false), (cNoLines, false), (cOff oa, false), (cPlain, false)], S4, .at e5⟩])
    (hw2 : run ProverX64V3Clmul.Ntt.RunClosure0.code jtE cutsE (dv + 1) (afterDiv 0 1 Sd) =
      some [⟨[(cShort on, true)], T0, .at e6⟩, ⟨[(cShort on, false)], Sh, .at head⟩])
    (hd : ProverX64V3Clmul.Ntt.RunClosure0.code[dv]? = some (divDir .W32 .rcx)) (h1 : divOk on Sd = true)
    (h2 : headOk on os bs Sh = true) (P : StreamPre st.data.dmem b pass s oa on os o R)
    (hbs : bs.eval (envE b pass R st.data) = base) (hpc : st.pc = Host.addrOf (k + i0))
    (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass) (hdf : st.data.df = false)
    (hRd : ∀ q, InRange b 520 q ∨ InRange pass 193 q → Rd q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => s'.pc = Host.addrOf (k + head) ∧
      Match (envE b pass R st.data) Sh s'.data ∧ RowAt st.data.dmem dst s pass (base + BitVec.ofNat 64 (8 * o))
        (b + 8#64) R 0 (fun _ => True) s'.data) st := by
  obtain ⟨v23, va, vn, vs, v40, v8⟩ := P.vals
  have hwf := P.wf
  obtain ⟨hR, hW⟩ := entry_acc (R := R) (st := st) (Wr := Wr) hRd
  have hpos := P.pos
  have hsm := P.small
  have hm0 : Match (envE b pass R st.data) sEntry st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, ?_, trivial⟩ trivial trivial trivial
    show reg st.data .r15 = pass + BitVec.ofInt 64 0
    rw [h15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  -- the tests
  have t1 : cPlain.eval (envE b pass R st.data) = false := by
    show (low .W8 ((envE b pass R st.data).load 0 23 1) == low .W8 (BitVec.ofNat 64 0)) = false
    rw [v23]
    decide
  have t2 : (cOff oa).eval (envE b pass R st.data) = false := by
    show (!(low .W64 ((envE b pass R st.data).load 0 oa 8) == low .W64 (BitVec.ofNat 64 0))) = false
    rw [va]
    decide
  have t3 : cNoLines.eval (envE b pass R st.data) = false := by
    show (low .W64 (rowLinesS.eval (envE b pass R st.data)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [v8]
    decide
  have t4 : (cSmall on).eval (envE b pass R st.data) = true := by
    show (low .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 ((envE b pass R st.data).load 0 on 8)
      (rowLinesS.eval (envE b pass R st.data))) (BitVec.ofNat 64 2305843004918726656)) ==
        low .W64 (BitVec.ofNat 64 0)) = true
    rw [vn, v8]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * R < 2 ^ 64 by omega)]
    exact and_mask (Nat.or_lt_two_pow hsm (by decide))
  refine walk_thenAcc hk hw1 hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hR hW hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (t1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (t2.symm.trans hcs.1) Bool.false_ne_true
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (t3.symm.trans hcs.1) Bool.false_ne_true
  · -- the division
    rintro s1 ⟨hm1, -, hpc1⟩
    have hpc1 : s1.pc = Host.addrOf (k + dv) := hpc1
    have hm1 : Match (envE b pass R st.data) Sd s1.data := hm1
    simp only [divOk, Bool.and_eq_true] at h1
    obtain ⟨⟨gax, gdx⟩, gcx⟩ := h1
    have hax : reg s1.data .rax = BitVec.ofNat 64 (8 * R) := by
      refine (hm1.regs .rax _ (of_decide_eq_true gax)).trans ?_
      show UnOp.apply .trunc .W32 ((envE b pass R st.data).load 0 on 8) = _
      rw [vn]
      exact ProverAsm.Commit.X64.Absorb.trunc32_apply hsm
    have hcx : reg s1.data .rcx = BitVec.ofNat 64 8 := (hm1.regs .rcx _ (of_decide_eq_true gcx)).trans v8
    have hdx : reg s1.data .rdx = BitVec.ofNat 64 0 := hm1.regs .rdx _ (of_decide_eq_true gdx)
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat hsm (show 8 < 2 ^ 32 by decide)
    obtain ⟨d1, pc1⟩ := s1
    simp only at hpc1
    subst hpc1
    refine (step_divAcc (Rd := Rd) (Wr := Wr) (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (NativeRustcX64.Sym.Cfg.placed_infix hk hd) hm1
      (by rw [show d1.regs.get64 .rdx = _ from hdx]; decide) (by rw [show d1.regs.get64 .rcx = _ from hcx]; decide)
      (by
        rw [show d1.regs.get64 .rax = _ from hax, show d1.regs.get64 .rcx = _ from hcx, hq,
          Nat.mul_div_cancel_left R (by decide)]
        rfl)
      (by
        rw [show d1.regs.get64 .rax = _ from hax, show d1.regs.get64 .rcx = _ from hcx, hr, Nat.mul_mod_right]
        rfl)).bindR fun s2 ⟨hpc2, hm2⟩ => ?_
    -- the remainder off, and the loop's registers
    have hleft : (Sym.bin .sub .W64 (.load 0 on 8) (.var 1)).eval (envE b pass R st.data) =
        BitVec.ofNat 64 (8 * R) := by
      show BinOp.apply .sub .W64 ((envE b pass R st.data).load 0 on 8) 0#64 = _
      rw [vn]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.sub_zero _
    refine walk_thenAcc hk hw2 hwf ⟨trivial, trivial, trivial⟩ hR hW hpc2 hm2 ⟨?_, ?_, trivial⟩
    · -- the group has a row or more
      rintro s' ⟨-, hcs, -⟩
      exfalso
      have h : ((!((low .W64 (rowLinesS.eval (envE b pass R st.data))).ult (low .W64 ((Sym.bin .sub .W64
          (.load 0 on 8) (.var 1)).eval (envE b pass R st.data))))) &&
        (!(low .W64 (rowLinesS.eval (envE b pass R st.data)) == low .W64 ((Sym.bin .sub .W64 (.load 0 on 8)
          (.var 1)).eval (envE b pass R st.data))))) = true := hcs.1
      rw [low_W64, low_W64, hleft, v8, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
        beq_eq_false_iff_ne] at h
      have h3 : ¬ (BitVec.ofNat 64 8).toNat < (BitVec.ofNat 64 (8 * R)).toNat := of_decide_eq_false h.1
      refine h.2 (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h3 ⊢
      omega
    · rintro s' ⟨hm, -, hpc'⟩
      have hm : Match (envE b pass R st.data) Sh s'.data := hm
      simp only [headOk, Bool.and_eq_true] at h2
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, gw⟩ := h2
      refine .done _ ⟨hpc', hm, hm.regs .rsp _ (of_decide_eq_true g1), ?_,
        (hm.regs .rcx _ (of_decide_eq_true g3)).trans v8, ?_, ?_, ?_, hm.regs .r8 _ (of_decide_eq_true g7),
        (hm.regs .rax _ (of_decide_eq_true g8)).trans hleft, hm.df.trans hdf, trivial, ?_⟩
      · refine (hm.regs .r15 _ (of_decide_eq_true g2)).trans ?_
        exact ProverX64V3Clmul.Trace.add_ofInt_zero _
      · refine (hm.regs .rsi _ (of_decide_eq_true g4)).trans ?_
        show BinOp.apply .shl .W64 (rowLinesS.eval (envE b pass R st.data)) (BitVec.ofNat 64 6) = _
        rw [v8]
        decide
      · refine (hm.regs .rdx _ (of_decide_eq_true g5)).trans ?_
        show BinOp.apply .add .W64 (bs.eval (envE b pass R st.data)) (BinOp.apply .mul .W64
          ((envE b pass R st.data).load 0 40 8) (BitVec.ofNat 64 8)) = _
        rw [ProverX64V3Clmul.Trace.add_apply, hbs, v40]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_mul, Nat.mul_comm]
      · refine ((hm.regs .rdi _ (of_decide_eq_true g6)).trans vs).trans ?_
        exact (BitVec.add_zero s).symm
      · exact (Moved.zero _ _ _).congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr =>
          absurd hr List.not_mem_nil
  · rintro s' ⟨-, hcs, -⟩
    exact absurd (hcs.1.symm.trans t4) Bool.false_ne_true

/-- **The streamed copy from the scratch**, from 1180: the window's words at R13, the stride in RBP. -/
theorem scratch_copy (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {w : BitVec 64} {I J : Nat}
    (P : StreamPre st.data.dmem b pass s 440 424 72 o R)
    (L : Lines st.data.dmem (lineDst (w + BitVec.ofNat 64 (8 * o)) I J) s pass (8 * R) J (InRange b 520) Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst (w + BitVec.ofNat 64 (8 * o)) I J c).toNat % 32 = 0)
    (hpc : st.pc = Host.addrOf (k + 1180)) (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass)
    (hdf : st.data.df = false) (h13 : reg st.data .r13 = w) (hbp : reg st.data .rbp = BitVec.ofNat 64 I) :
    Eventually (step1Acc Rd Wr Host.exe) (Streamed k st.data.dmem (lineDst (w + BitVec.ofNat 64 (8 * o)) I J) s pass
      (b + 8#64) R) st := by
  refine (entry_run (dst := lineDst (w + BitVec.ofNat 64 (8 * o)) I J) hk wA1_run wA2_run code_divs.1 wA1_ok wA2_ok.1 P
    h13 hpc hsp h15 hdf fun q hq => L.read q (hq.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h))).bindR
    fun s' ⟨hpc', hm, A⟩ => ?_
  exact streamA hk P.pos L hal hpc' ⟨A.rsp, A.r15, A.rcx, A.rsi, A.rdx, A.rdi, A.r8, A.rax, A.df,
    (hm.regs .r11 _ wA2_ok.2).trans hbp, A.mem⟩

/-- **The streamed copy from the stage**, from 1207: the window's words at `w`, a word of the frame at 176, the stride
in the frame at 24. -/
theorem stage_copy (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {w : BitVec 64} {I J : Nat}
    (P : StreamPre st.data.dmem b pass s 432 416 56 o R)
    (L : Lines st.data.dmem (lineDst (w + BitVec.ofNat 64 (8 * o)) I J) s pass (8 * R) J (InRange b 520) Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst (w + BitVec.ofNat 64 (8 * o)) I J c).toNat % 32 = 0)
    (hpc : st.pc = Host.addrOf (k + 1207)) (hsp : rspOf st.data = b + 8#64) (h15 : reg st.data .r15 = pass)
    (hdf : st.data.df = false) (hw : WordAt st.data.dmem (b + BitVec.ofNat 64 176) 8 w.toNat)
    (hI : WordAt st.data.dmem (b + BitVec.ofNat 64 24) 8 I) :
    Eventually (step1Acc Rd Wr Host.exe) (Streamed k st.data.dmem (lineDst (w + BitVec.ofNat 64 (8 * o)) I J) s pass
      (b + 8#64) R) st := by
  refine (entry_run (dst := lineDst (w + BitVec.ofNat 64 (8 * o)) I J) hk wB1_run wB2_run code_divs.2 wB1_ok wB2_ok P
    ((ProverX64V3Clmul.Trace.eval_load hw).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)) hpc hsp h15 hdf
    fun q hq => L.read q (hq.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h))).bindR fun s' ⟨hpc', _, A⟩ => ?_
  exact streamB hk P.pos L hal P.bnw P.bmap hI hpc' A

end

end

#guard_axioms scratch_copy
#guard_axioms stage_copy

end ProverX64V3Clmul.Ntt.GatheredRun
