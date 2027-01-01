module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcGather
public import ProverX64V3Clmul.Ntt.GatheredRun.DivMem
public import ProverAsm.Commit.X64.Keep.PlanArith
public meta import ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: from a task's start to its stage filled

From 461 the code divides the stage's words by a row's words, takes the remainder off, and gathers the task's rows from
the window's first block. The remainder is 0. The division is 64 bits wide (476), or 32 bits (481) if both numbers are
below `2 ^ 32`.

- `StageEnv`: the memory that this part reads and writes. The frame starts at `b`.
- `stage_div`: from 461 to the quotient (482).
- `stage_quot`: from 482 to the loop that gathers the rows (497), at row 0.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- The divisor, a row's words, in the frame. -/
abbrev rowMem (w : Width) : RegOrMem w := .mem ⟨some (.reg .rsp), none, .int64 16, none⟩

sym_walk wWJump := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 477 (initRo [] [])

/-- The registers after the division. -/
def quotRegsW : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdx, .var 1), (.r8, .load 3 0 8), (.rsi, .load 1 136 8), (.r9, .load 0 80 8),
    (.rcx, .reg .rcx), (.rdi, .reg .rdi), (.r10, .reg .r10)]

/-- **The memory of this part**: the frame, which it writes, and the pass, the window's record, the word with the
window's address and `memcpy`'s GOT slot, which it reads. -/
structure StageEnv [Kraken.Labels] (d : DataMem) (b pass win basep : BitVec 64) (Rd Wr : BitVec 64 → Prop) : Prop where
  fram : Mapped d b 520 ∧ NoWrap b 520
  pas : Mapped d pass 193 ∧ NoWrap pass 193 ∧ Apart b 520 pass 193
  recd : Mapped d win 40 ∧ NoWrap win 40 ∧ Apart b 520 win 40
  base : Mapped d basep 8 ∧ NoWrap basep 8 ∧ Apart b 520 basep 8
  got : WordAt d (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8 ∧
    Apart b 520 (gotAddr "memcpy") 8
  facc : ∀ i < 520, Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)
  pacc : ∀ i < 193, Rd (pass + BitVec.ofNat 64 i)
  racc : ∀ i < 40, Rd (win + BitVec.ofNat 64 i)
  bacc : ∀ i < 8, Rd (basep + BitVec.ofNat 64 i)
  gacc : ∀ i < 8, Rd (gotAddr "memcpy" + BitVec.ofNat 64 i)

/-- The environment from 461: the division's quotient and remainder are the variables 0 and 1. -/
def envS (b pass win basep : BitVec 64) (R : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d [(b, 520), (pass, 193), (win, 40), (basep, 8)] (fun j => if j = 0 then BitVec.ofNat 64 R else 0#64)
    with roRegions := [1, 2, 3] }

/-- The environment from 482: the frame and `memcpy`'s GOT slot. -/
def envQ [Kraken.Labels] (b : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(b, 520), (gotAddr "memcpy", 8)] with roRegions := [1] }

/-- **At the quotient** (482), from the memory `d0`: the window's words at `w`, rows of `n` words `step` rows apart, a
stage of `R` rows, and the registers RCX, RDI and R10 of the state `m`. -/
structure AtQuot [Host] (k : Nat) (b w : BitVec 64) (n R step : Nat) (m : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 482)
  rsp : reg s.data .rsp = b + 8#64
  rdx : reg s.data .rdx = 0#64
  r8 : reg s.data .r8 = w
  rsi : reg s.data .rsi = BitVec.ofNat 64 step
  r9 : reg s.data .r9 = BitVec.ofNat 64 (n * R)
  rcx : reg s.data .rcx = reg m .rcx
  rdi : reg s.data .rdi = reg m .rdi
  r10 : reg s.data .r10 = reg m .r10
  df : s.data.df = false
  row : WordAt s.data.dmem (b + BitVec.ofNat 64 24) 8 n
  kept : Kept m.dmem s.data.dmem
  same : SameOutside m.dmem s.data.dmem (InRange (b + BitVec.ofNat 64 24) 8)

/-- **At the gathering loop's head** (497), at row 0: the rows start at `w`, `n * p` words on. -/
structure AtGather [Host] (k : Nat) (b w sg : BitVec 64) (n R step p : Nat) (d0 : DataMem) (s : MachineState) :
    Prop where
  pc : s.pc = Host.addrOf (k + 497)
  rsp : reg s.data .rsp = b + 8#64
  r12 : reg s.data .r12 = (Kraken.label! "memcpy").toBitVec
  r13 : reg s.data .r13 = sg
  r15 : reg s.data .r15 = w + BitVec.ofNat 64 (n * p * 8)
  rbp : reg s.data .rbp = BitVec.ofNat 64 (n * R)
  df : s.data.df = false
  row : WordAt s.data.dmem (b + BitVec.ofNat 64 24) 8 n
  stride : WordAt s.data.dmem (b + BitVec.ofNat 64 40) 8 (BitVec.ofNat 64 (step * n * 8)).toNat
  kept : Kept d0 s.data.dmem
  same : SameOutside d0 s.data.dmem fun q =>
    InRange (b + BitVec.ofNat 64 24) 8 q ∨ InRange (b + BitVec.ofNat 64 40) 8 q

end

public section

/-! ## The walks -/

theorem wWStage_div : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 461 sStageW =
      some [⟨[(cNoRowW, true)], S0, .at 1550⟩, ⟨[(cThinW, true), (cNoRowW, false)], S1, .at 481⟩,
        ⟨[(cThinW, false), (cNoRowW, false)], S2, .at 476⟩] ∧
    (regsOk [(.rax, .un .trunc .W32 (.load 0 80 8)), (.rdx, .lit 0)] S1 = true ∧
      S1.readRM (rowMem .W32) = some (.un (.bytes 0 4) .W64 rowS) ∧
      slotsOk 520 [] [(24, rowS)] (afterDiv 0 1 S1) = true ∧ regsOk quotRegsW (afterDiv 0 1 S1) = true) ∧
    regsOk [(.rax, .load 0 80 8), (.rdx, .lit 0)] S2 = true ∧ S2.readRM (rowMem .W64) = some rowS ∧
      slotsOk 520 [] [(24, rowS)] (afterDiv 0 1 S2) = true ∧ regsOk quotRegsW (afterDiv 0 1 S2) = true :=
  ⟨_, _, _, wWStage, by decide +kernel⟩

theorem wWJump_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 477 (initRo [] []) =
      some [⟨[], S, .at 482⟩] ∧ keepsRegs [] S = true ∧ ProverX64V3Clmul.Trace.writesIn [] S = true :=
  ⟨_, wWJump, by decide +kernel⟩

theorem code_divW :
    ProverX64V3Clmul.Ntt.RunClosure0.code[476]? = some (.instr (.regular .W64 .W64 (.div (rowMem .W64)))) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[481]? = some (.instr (.regular .W64 .W32 (.div (rowMem .W32)))) := by
  decide +kernel

/-! ## The numbers -/

/-- Three bits to the left are 8 times the number. -/
theorem shl3_apply (a : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (a * 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  change BitVec.ofNat 64 a <<< 3 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem mul_apply (a c : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a * c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_mul a c).symm

theorem sub_ofNat {a c : Nat} (h : c ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a - c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  change BitVec.ofNat 64 a - BitVec.ofNat 64 c = _
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- A byte of the slot `o` of the frame at `b`, by its offset. -/
theorem inRange_slot {b q : BitVec 64} {o : Nat} (h1 : o ≤ (q - b).toNat) (h2 : (q - b).toNat < o + 8) :
    InRange (b + BitVec.ofNat 64 o) 8 q := by
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 ((q - b).toNat - o) = q := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1, BarFix.at_off]
  have h := ProverAsm.Runtime.inRange_ofLt (a := b + BitVec.ofNat 64 o) (n := 8)
    (show (q - b).toNat - o < 8 by omega)
  rwa [e] at h

/-- A walk that writes one slot of the frame changes only its bytes. -/
theorem slot_same [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} {b : BitVec 64} (hm : Match env S m)
    (hwf : env.WFRo) (hb0 : env.regions[0]? = some (b, 520)) {o : Nat}
    (gw : ProverX64V3Clmul.Trace.writesIn [0] S = true)
    (gm : ProverX64V3Clmul.Runtime.keepsOff 0 520 [(o, o + 8)] S.mem = true) {q : BitVec 64}
    (hq : ¬ InRange (b + BitVec.ofNat 64 o) 8 q) : m.dmem.get? q = env.mem0.get? q := by
  by_cases hin : InRange b 520 q
  · have h := keep_byte hm hb0 gm (o := (q - b).toNat) hin fun ab hab h' => by
      obtain rfl := List.mem_singleton.mp hab
      exact hq (inRange_slot h'.1 h'.2)
    rwa [BarFix.at_off] at h
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr a m' hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-! ## The runs -/

section
variable [Host] {k n R step : Nat} {b pass win basep w sg : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

omit [Host] in
/-- The regions from 461 are well formed. -/
theorem envS_wf [Kraken.Labels] {d : MachineData} (E : StageEnv d.dmem b pass win basep Rd Wr) :
    (envS b pass win basep R d).WFRo := by
  refine Env.wf_of_ro ⟨E.fram, ⟨E.pas.1, E.pas.2.1⟩, ⟨E.recd.1, E.recd.2.1⟩, ⟨E.base.1, E.base.2.1⟩, trivial⟩
    fun r r' x x' m m' hr hne h1 h2 => ?_
  have h3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have h4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · cases h1
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl
    · cases h2
      exact E.pas.2.2
    · cases h2
      exact E.recd.2.2
    · cases h2
      exact E.base.2.2
  · exact absurd List.mem_cons_self hr
  · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
  · exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr

omit [Host] in
/-- The accesses from 461. -/
theorem envS_acc [Kraken.Labels] {d : MachineData} (E : StageEnv d.dmem b pass win basep Rd Wr) :
    (∀ (r : Nat) (a : BitVec 64) (m : Nat), (envS b pass win basep R d).regions[r]? = some (a, m) → ∀ i < m,
      Rd (a + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (a : BitVec 64) (m : Nat), (envS b pass win basep R d).regions[r]? = some (a, m) →
      r ∉ (envS b pass win basep R d).roRegions → ∀ i < m, Wr (a + BitVec.ofNat 64 i) := by
  refine ⟨fun r a m hb i hi => ?_, fun r a m hb hr i hi => ?_⟩
  · rcases r with _ | _ | _ | _ | r
    · cases hb
      exact (E.facc i hi).1
    · cases hb
      exact E.pacc i hi
    · cases hb
      exact E.racc i hi
    · cases hb
      exact E.bacc i hi
    · simp [envS, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | _ | r
    · cases hb
      exact (E.facc i hi).2
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr
    · simp [envS, Env.ofMachine] at hb

/-- What the state after the division says of the machine. -/
theorem quot_of_match {S' : SState} {m : MachineData} {s : MachineState}
    (E : StageEnv m.dmem b pass win basep Rd Wr) (h80 : WordAt m.dmem (b + BitVec.ofNat 64 80) 8 (n * R))
    (h96 : WordAt m.dmem (pass + BitVec.ofNat 64 96) 8 n) (h136 : WordAt m.dmem (pass + BitVec.ofNat 64 136) 8 step)
    (ha : WordAt m.dmem basep 8 w.toNat) (hdf : m.df = false) (hs : slotsOk 520 [] [(24, rowS)] S' = true)
    (hr : regsOk quotRegsW S' = true) (hm : Match (envS b pass win basep R m) S' s.data)
    (hpc : s.pc = Host.addrOf (k + 482)) : AtQuot k b w n R step m s := by
  have hwf := envS_wf (R := R) E
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  have hb0 : (envS b pass win basep R m).regions[0]? = some (b, 520) := rfl
  simp only [regsOk, quotRegsW, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hr
  have v96 : rowS.eval (envS b pass win basep R m) = BitVec.ofNat 64 n := ProverX64V3Clmul.Trace.eval_load h96
  have v0 : (Sym.load 3 0 8).eval (envS b pass win basep R m) = BitVec.ofNat 64 w.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by
      show WordAt m.dmem (basep + BitVec.ofNat 64 0) 8 _
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hn64 : n < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt h96
  refine ⟨hpc, hm.regs .rsp _ g1, hm.regs .rdx _ g2, (hm.regs .r8 _ g3).trans (v0.trans ?_),
    (hm.regs .rsi _ g4).trans (ProverX64V3Clmul.Trace.eval_load h136),
    (hm.regs .r9 _ g5).trans (ProverX64V3Clmul.Trace.eval_load h80), hm.regs .rcx _ g6, hm.regs .rdi _ g7,
    hm.regs .r10 _ g8, hm.df.trans hdf, ?_, hm.kept_ro hwf, fun q hq => ?_⟩
  · exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  · have h := wrote_word hm hb0 (o := 24) (by decide) (gs (24, rowS) List.mem_cons_self) v96
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h
  · exact slot_same hm hwf hb0 gw gm hq

/-- **From 461 to the quotient.** -/
theorem stage_div (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (E : StageEnv st.data.dmem b pass win basep Rd Wr) (hn : 0 < n)
    (h80 : WordAt st.data.dmem (b + BitVec.ofNat 64 80) 8 (n * R))
    (h96 : WordAt st.data.dmem (pass + BitVec.ofNat 64 96) 8 n)
    (h136 : WordAt st.data.dmem (pass + BitVec.ofNat 64 136) 8 step) (ha : WordAt st.data.dmem basep 8 w.toNat)
    (hpc : st.pc = Host.addrOf (k + 461)) (hsp : reg st.data .rsp = b + 8#64) (hax : reg st.data .rax = basep)
    (h15 : reg st.data .r15 = pass) (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe) (AtQuot k b w n R step st.data) st := by
  obtain ⟨S0, S1, S2, hw, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := wWStage_div
  obtain ⟨SJ, hwJ, hkJ, hzJ⟩ := wWJump_run
  have hwf := envS_wf (R := R) E
  obtain ⟨hR, hW⟩ := envS_acc (R := R) E
  have hn64 : n < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt h96
  have hnR64 : n * R < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt h80
  have v96 : rowS.eval (envS b pass win basep R st.data) = BitVec.ofNat 64 n := ProverX64V3Clmul.Trace.eval_load h96
  have v80 : (envS b pass win basep R st.data).load 0 80 8 = BitVec.ofNat 64 (n * R) :=
    ProverX64V3Clmul.Trace.eval_load h80
  have hm0 : Match (envS b pass win basep R st.data) sStageW st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hsp, ?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .r15 = pass + BitVec.ofInt 64 0
      rw [h15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show reg st.data .rax = basep + BitVec.ofInt 64 0
      rw [hax, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hq : n * R / n = R := Nat.mul_div_cancel_left R hn
  have hr0 : n * R % n = 0 := Nat.mul_mod_right n R
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial⟩ hR hW hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- a row has a word
    rintro s' ⟨-, hcs, -⟩
    exfalso
    have h : (low .W64 (BinOp.apply .and .W64 (rowS.eval (envS b pass win basep R st.data))
      (rowS.eval (envS b pass win basep R st.data))) == low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    rw [v96] at h
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, Nat.zero_mod] at h1
    exact Nat.ne_of_gt hn h1
  · -- 32 bits
    rintro ⟨d1, pc1⟩ ⟨hm1, hcs, hpc1⟩
    have hpc1 : pc1 = Host.addrOf (k + 481) := hpc1
    subst hpc1
    have hc : cThinW.eval (envS b pass win basep R st.data) = decide (n * R < 2 ^ 32 ∧ n < 2 ^ 32) := by
      refine Eq.trans ?_ (ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hnR64 hn64)
      show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
        ((envS b pass win basep R st.data).load 0 80 8) (rowS.eval (envS b pass win basep R st.data)))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
      rw [v80, v96]
    obtain ⟨s80, s96⟩ := of_decide_eq_true (hc.symm.trans hcs.1)
    simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at a1
    have rax1 : d1.regs.get64 .rax = BitVec.ofNat 64 (n * R) := by
      refine (hm1.regs .rax _ a1.1).trans ?_
      show UnOp.apply .trunc .W32 ((envS b pass win basep R st.data).load 0 80 8) = _
      rw [v80]
      exact ProverAsm.Commit.X64.Absorb.trunc32_apply s80
    have rdx1 : d1.regs.get64 .rdx = BitVec.ofNat 64 0 := hm1.regs .rdx _ a1.2
    have hdv : (Sym.un (.bytes 0 4) .W64 rowS).eval (envS b pass win basep R st.data) = BitVec.ofNat 64 n := by
      show bytesOf (rowS.eval (envS b pass win basep R st.data)) 0 4 = _
      rw [v96]
      exact bytesOf_eq_of_lt (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨hq1, hr1⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat s80 s96
    refine (step_divRMAcc (Rd := Rd) (Wr := Wr) (Or.inl rfl) (o := rowMem .W32) (i := 0) (j := 1)
      (NativeRustcX64.Sym.Cfg.placed_infix hk code_divW.2) hm1 hwf a2 hR hW (by rw [rdx1]; rfl)
      (by rw [hdv]; exact ProverAsm.Commit.X64.Absorb.low32_ne s96 hn) (by rw [rax1, hdv, hq1, hq]; rfl)
      (by rw [rax1, hdv, hr1, hr0]; rfl)).monoR fun s2 ⟨hpc2, hm2⟩ => ?_
    exact quot_of_match E h80 h96 h136 ha hdf a3 a4 hm2 hpc2
  · -- 64 bits, then a jump
    rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
    have hpc1 : pc1 = Host.addrOf (k + 476) := hpc1
    subst hpc1
    simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at b1
    have rax1 : d1.regs.get64 .rax = BitVec.ofNat 64 (n * R) := (hm1.regs .rax _ b1.1).trans v80
    have rdx1 : d1.regs.get64 .rdx = BitVec.ofNat 64 0 := hm1.regs .rdx _ b1.2
    obtain ⟨hq1, hr1⟩ := ProverAsm.Commit.X64.Absorb.div64_apply (n * R) n hnR64 hn64
    refine (step_divRMAcc (Rd := Rd) (Wr := Wr) (Or.inr rfl) (o := rowMem .W64) (i := 0) (j := 1)
      (NativeRustcX64.Sym.Cfg.placed_infix hk code_divW.1) hm1 hwf b2 hR hW (by rw [rdx1]; rfl)
      (by
        rw [v96, low_W64]
        intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h1
        exact Nat.ne_of_gt hn h1)
      (by rw [rax1, v96, hq1, hq]; rfl) (by rw [rax1, v96, hr1, hr0]; rfl)).bindR fun s2 ⟨hpc2, hm2⟩ => ?_
    refine walk_thenAcc hk hwJ (wfZ s2.data) ⟨trivial, trivial⟩ (fun r x m hb => ?_) (fun r x m hb => ?_) hpc2
      (matchZ s2.data) ⟨fun s3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    · simp [envZ, Env.ofMachine] at hb
    · simp [envZ, Env.ofMachine] at hb
    · -- the jump changes only the program counter
      have hd : ∀ q, s3.data.dmem.get? q = s2.data.dmem.get? q := fun q =>
        ProverX64V3Clmul.Trace.get?_of_unwritten hm3 (wfZ _) hzJ fun r hr => absurd hr List.not_mem_nil
      have hg : ∀ r, reg s3.data r = reg s2.data r := fun r => hm3.regs r _ (keepsRegs_get hkJ rfl)
      have Q := quot_of_match (k := k) (s := ⟨s2.data, Host.addrOf (k + 482)⟩) E h80 h96 h136 ha hdf b3 b4 hm2 rfl
      exact ⟨hpc3, (hg _).trans Q.rsp, (hg _).trans Q.rdx, (hg _).trans Q.r8, (hg _).trans Q.rsi, (hg _).trans Q.r9,
        (hg _).trans Q.rcx, (hg _).trans Q.rdi, (hg _).trans Q.r10, hm3.df.trans Q.df,
        Q.row.of_agree fun i _ => hd _, fun q hq => by rw [hd]; exact Q.kept q hq,
        fun q hq => (hd q).trans (Q.same q hq)⟩

/-- **From the quotient to the loop that gathers the rows**, for a task at the row `t` of a block whose first row is
`fb`, in a window whose first row is `fr`. -/
theorem stage_quot (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {m : MachineData}
    {t fb fr : Nat}
    (E : StageEnv st.data.dmem b pass win basep Rd Wr) (hR : 0 < R) (hf : fr ≤ t + fb)
    (h56 : WordAt st.data.dmem (b + BitVec.ofNat 64 56) 8 sg.toNat)
    (h64 : WordAt st.data.dmem (b + BitVec.ofNat 64 64) 8 t) (hnR : n * R < 2 ^ 64)
    (hcx : reg m .rcx = BitVec.ofNat 64 n) (hdi : reg m .rdi = BitVec.ofNat 64 fb)
    (h10 : reg m .r10 = BitVec.ofNat 64 fr) (Q : AtQuot k b w n R step m st) :
    Eventually (step1Acc Rd Wr Host.exe) (AtGather k b w sg n R step (t + fb - fr) m.dmem) st := by
  obtain ⟨S0, S1, hw, hs, hr⟩ := wWQuot_run
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5⟩ := hr
  have hb0 : (envQ b st.data).regions[0]? = some (b, 520) := rfl
  have hwf : (envQ b st.data).WFRo := by
    refine Env.wf_of_ro ⟨E.fram, ⟨E.got.1.1, E.got.2.1⟩, trivial⟩ fun r r' x x' j j' hr hne h1 h2 => ?_
    have h3 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have h4 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases h1
      cases h2
      exact E.got.2.2
  have hm0 : Match (envQ b st.data) sQuotW st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨Q.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have v24 : (envQ b st.data).load 0 24 8 = BitVec.ofNat 64 n := ProverX64V3Clmul.Trace.eval_load Q.row
  have v64 : (envQ b st.data).load 0 64 8 = BitVec.ofNat 64 t := ProverX64V3Clmul.Trace.eval_load h64
  have v56 : (envQ b st.data).load 0 56 8 = BitVec.ofNat 64 sg.toNat := ProverX64V3Clmul.Trace.eval_load h56
  have vg : (envQ b st.data).load 1 0 8 = BitVec.ofNat 64 (Kraken.label! "memcpy").toBitVec.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact E.got.1)
  have vleft : leftW.eval (envQ b st.data) = BitVec.ofNat 64 (n * R) := by
    show BinOp.apply .sub .W64 (reg st.data .r9) (reg st.data .rdx) = _
    rw [Q.r9, Q.rdx]
    exact sub_ofNat (c := 0) (Nat.zero_le _)
  have hle : n ≤ n * R := Nat.le_mul_of_pos_right n hR
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r a j hb i hi => ?_) (fun r a j hb hr i hi => ?_) Q.pc
    hm0 ⟨?_, ?_, trivial⟩
  · rcases r with _ | _ | r
    · cases hb
      exact (E.facc i hi).1
    · cases hb
      exact E.gacc i hi
    · simp [envQ, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact (E.facc i hi).2
    · exact absurd List.mem_cons_self hr
    · simp [envQ, Env.ofMachine] at hb
  · -- the stage has a row
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : ((!((low .W64 ((envQ b st.data).load 0 24 8)).ult (low .W64 (leftW.eval (envQ b st.data))))) &&
      (!(low .W64 ((envQ b st.data).load 0 24 8) == low .W64 (leftW.eval (envQ b st.data))))) = true := hcs.1
    rw [low_W64, low_W64, v24, vleft, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    have h1 : ¬ (BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 (n * R)).toNat := of_decide_eq_false h.1
    refine h.2 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnR, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hnR)]
      at h1 ⊢
    omega
  · rintro s ⟨hm, -, hpc⟩
    have hm : Match (envQ b st.data) S1 s.data := hm
    have hin40 : ∀ q, ¬ InRange (b + BitVec.ofNat 64 40) 8 q → s.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq => slot_same hm hwf hb0 gw gm hq
    refine .done _ ⟨hpc, hm.regs .rsp _ g1, (hm.regs .r12 _ g2).trans (vg.trans ?_),
      (hm.regs .r13 _ g3).trans (v56.trans ?_), (hm.regs .r15 _ g5).trans ?_, (hm.regs .rbp _ g4).trans vleft,
      hm.df.trans Q.df, ?_, ?_, fun q hq => hm.kept_ro hwf q (Q.kept q hq), fun q hq => ?_⟩
    · exact ProverX64V3Clmul.Trace.ofNat_toNat' _
    · exact ProverX64V3Clmul.Trace.ofNat_toNat' _
    · show BinOp.apply .add .W64 (reg st.data .r8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (reg st.data .rcx)
        (BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((envQ b st.data).load 0 64 8) (reg st.data .rdi))
          (reg st.data .r10))) (BitVec.ofNat 64 8)) = _
      rw [Q.r8, Q.rcx, Q.rdi, Q.r10, hcx, hdi, h10, v64, ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 t),
        ← BitVec.ofNat_add, sub_ofNat hf, mul_apply, mul_apply, ProverX64V3Clmul.Trace.add_apply]
    · refine Q.row.of_agree fun i hi => hin40 _ fun h' => ?_
      have h1 := NativeRustcX64.Sym.toNat_add_ofNat b 40 (by have := E.fram.2; unfold NoWrap at this; omega)
      have h2 := NativeRustcX64.Sym.toNat_add_ofNat b (24 + i) (by have := E.fram.2; unfold NoWrap at this; omega)
      have h3 := E.fram.2
      unfold NoWrap at h3
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, NativeRustcX64.Sym.inRange_iff (by omega), h1, h2] at h'
      omega
    · refine wrote_word hm hb0 (o := 40) (by decide) (gs _ List.mem_cons_self) ?_
      show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (reg st.data .rsi) ((envQ b st.data).load 0 24 8))
        (BitVec.ofNat 64 3) = _
      rw [Q.rsi, v24, mul_apply, shl3_apply]
    · exact (hin40 q fun h' => hq (.inr h')).trans (Q.same q fun h' => hq (.inl h'))

end

end

#guard_axioms stage_div
#guard_axioms stage_quot

end ProverX64V3Clmul.Ntt.GatheredRun
