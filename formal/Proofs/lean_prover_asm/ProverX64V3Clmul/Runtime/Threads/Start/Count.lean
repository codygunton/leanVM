import ProverX64V3Clmul.Runtime.Threads.Start.Lift
import ProverX64V3Clmul.Runtime.Threads.Drain.Piece
import ProverX64V3Clmul.Runtime.Threads.Start.LazyCas

/-!
# The count's and `DTORS`' steps (threads, a thread's start)

The handle's strong count at `tp` and std's `DTORS` key are the two words of `thread_start` that the other threads may
change, so their accesses are steps from every view (`Start/Lift.lean`'s `cnt_stepAt`, `dtors_stepAt`). Here:

- `one_cnt`, `one_dtors`: each reads one aligned span of 8 bytes, so it reads in one piece (`OnePiece`), and
  `cnt_stepA`, `dtors_stepA` are the steps with `Atomic`'s clauses (`StepA`), reading only their word;
- `cnt_inc`, `cnt_dec`: the count's value after the `lock incq` (9) and the `lock decq` (60) from its value `x` before,
  and the flags that `inc_run` and `drop_run` branch on: below `2 ^ 63 - 1` the `lock incq` leaves SF = OF and ZF
  clear (no overflow, to 14), and from `2` or more the `lock decq` leaves ZF clear (a reference left, to `free`);
- `cnt_mem`: the count's step in the run. A `lock` instruction drains (`step_drains`), so the view is memory before
  and after, and the count goes from its word in memory `x` to `x ± 1`, no other byte changed. With `CountOn` (the
  view holds the thread's own `v` references and the others' `o k`) this is the count's value at 9 and 60.
-/

namespace ProverAsm.Threads.Start

open Kraken.X64 NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverX64V3Clmul.Runtime
open ProverAsm.Threads.DrainWalk (OneSpan one_whole stepS_of_interp size_pos allS_read allS_write allS_exec)

namespace ThreadStart

theorem code9 : ThreadStart.code[9]? = some ⸨dir| lock incq (%r15) ⸩ := by decide +kernel
theorem code60 : ThreadStart.code[60]? = some ⸨dir| lock decq (%r15) ⸩ := by decide +kernel
theorem code24 : ThreadStart.code[24]? = some
    ⸨dir| movq _RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS(%rip), %rdi ⸩ := by
  decide +kernel
theorem code86 : ThreadStart.code[86]? = some
    ⸨dir| movq _RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS(%rip), %rdi ⸩ := by
  decide +kernel

/-- A `sym(%rip)` address as Kraken computes it at the next instruction's address `a`: the symbol's. -/
theorem rip_at (a b : Int64) : BitVec.zeroExtend 64 (BitVec.ofInt 64 (a.toInt + 0 + (b - a).toInt)) = b.toBitVec := by
  show BitVec.setWidth 64 _ = _
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [Host] {k : Nat} (hp : Placed ThreadStart.code k)
include hp

/-- **The count's `lock incq` and `lock decq` read one aligned span of 8 bytes** (9, 60), the count's at R15. -/
theorem one_cnt {j : Nat} (hj : j = 9 ∨ j = 60) {m : MachineData} (hn : (reg m .r15).toNat + 8 ≤ 2 ^ 64)
    (hal : (reg m .r15).toNat % 8 = 0) (hmap : Mapped m.dmem (reg m .r15) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + j)⟩ (OneSpan (reg m .r15)) := by
  obtain ⟨v, hv⟩ := LibcWitness.loadInt_mapped hmap
  obtain ⟨hk⟩ : Nonempty ((⸨dir| lock incq (%r15) ⸩ :: []).IsInfixAt Host.prog (k + j) ∨
      (⸨dir| lock decq (%r15) ⸩ :: []).IsInfixAt Host.prog (k + j)) := by
    rcases hj with rfl | rfl
    · exact ⟨.inl (Cfg.placed_infix hp code9)⟩
    · exact ⟨.inr (Cfg.placed_infix hp code60)⟩
  rcases hk with hk | hk <;>
  · refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Reg64s.get64,
      BitVec.toAddressSize, BitVec.signed, DrainWalk.take_64_self, DrainWalk.addr_disp, Int64.toBitVec_ofNat,
      MachineData.rmw, Kraken.Effects.rmw]
    rw [show m.regs.r15.toBitVec + 0 = reg m .r15 from BitVec.add_zero _]
    refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ allS_write hn (by decide) fun _ ↦ ?_)
    simp only [show Width.W64.bytes = 8 from rfl, hv]
    exact one_whole h1 h2 hal hn

/-- **`DTORS`' loads read one aligned span of 8 bytes** (24, 86). -/
theorem one_dtors {j : Nat} (hj : j = 24 ∨ j = 86) {m : MachineData}
    (hn : (addrOf dtorsLabel).toNat + 8 ≤ 2 ^ 64) (hal : (addrOf dtorsLabel).toNat % 8 = 0)
    (hmap : Mapped m.dmem (addrOf dtorsLabel) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + j)⟩ (OneSpan (addrOf dtorsLabel)) := by
  obtain ⟨v, hv⟩ := LibcWitness.loadInt_mapped hmap
  have hk : (⸨dir| movq _RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS(%rip), %rdi ⸩
      :: []).IsInfixAt Host.prog (k + j) := by
    rcases hj with rfl | rfl
    · exact Cfg.placed_infix hp code24
    · exact Cfg.placed_infix hp code86
  refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, rip_at]
  rw [show (Kraken.label! "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS").toBitVec =
    addrOf dtorsLabel from rfl]
  refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ ?_)
  simp only [show Width.W64.bytes = 8 from rfl, hv, MachineData.set]
  exact one_whole h1 h2 hal hn

end

end ThreadStart

/-! ## The count's value -/

section
variable [Host]

private theorem load8 {m : MachineData} {tp : BitVec 64} {x : Nat} (hx : WordAt m.dmem tp 8 x) :
    (envF tp 8 m 0).load 0 0 8 = BitVec.ofNat 64 x := by
  have h := load_frame (ret := 0) hx.1 (off := 0) (m := 8) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hx.2] at h
  exact h

/-- **The count after a `lock incq` from `x`** (`thread_start` 9, the loop head's 27; `f` the step's flags): `x + 1`,
and below `2 ^ 63 - 1` no overflow (SF = OF) and not zero (ZF clear), so `inc_run` goes on to `CURRENT`'s address
(14) and `sInc_run` to the `Once` word, not to the overflow's `ud2`. -/
theorem cnt_inc {m : MachineData} {tp : BitVec 64} {x : Nat} (hx : WordAt m.dmem tp 8 x) (hlt : x + 1 < 2 ^ 63)
    {f : SFlags} (hz : f.zf = some (.cmp .eq .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1)) (.lit 0)))
    (hs : f.sf = some (.msb .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1))))
    (ho : f.of = some (.cmp .incV .W64 (.load 0 0 8) (.load 0 0 8)))
    {st : StatusFlags} (hfl : FlagsOk (envF tp 8 m 0) f st) :
    ((Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval (envF tp 8 m 0)).toNat = x + 1 ∧ st.sf = st.of ∧
      st.zf = false := by
  rw [hfl.2.2.1 _ hs, hfl.2.2.2 _ ho, hfl.2.1 _ hz]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, load8 hx, low, ext, Width.bits, BitVec.setWidth_eq]
  have hx64 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 x = b at hx64 ⊢
  subst hx64
  have h1 : (b + 1#64).toNat = b.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨h1, ?_, ?_⟩
  · simp only [BitVec.signed, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
      show (1 : BitVec 64) = 1#64 from rfl, h1, show 2 * (b.toNat + 1) < 2 ^ 64 by omega,
      show 2 * b.toNat < 2 ^ 64 by omega, ite_true, Nat.cast_add, Nat.cast_one, bne_self_eq_false,
      decide_eq_false_iff_not]
    omega
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp [h1] at this

/-- **The count after a `lock decq` from `x`** (`thread_start` 60, the loop head's 39; `f` the step's flags): `x - 1`,
and from `2` or more not zero (ZF clear), so `drop_run` goes on to `free` of the box (66), not to `drop_slow`. -/
theorem cnt_dec {m : MachineData} {tp : BitVec 64} {x : Nat} (hx : WordAt m.dmem tp 8 x) (h2 : 2 ≤ x)
    {f : SFlags} (hz : f.zf = some (.cmp .eq .W64 (.bin .sub .W64 (.load 0 0 8) (.lit 1)) (.lit 0)))
    {st : StatusFlags} (hfl : FlagsOk (envF tp 8 m 0) f st) :
    ((Sym.bin .sub .W64 (.load 0 0 8) (.lit 1)).eval (envF tp 8 m 0)).toNat = x - 1 ∧ st.zf = false := by
  rw [hfl.2.1 _ hz]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, load8 hx, low, ext, Width.bits, BitVec.setWidth_eq]
  have hxl : x < 2 ^ 64 := hx.2 ▸ wordOf_lt8 m.dmem tp
  have hx64 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 x = b at hx64 ⊢
  subst hx64
  have h1 : (b - 1#64).toNat = b.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
  refine ⟨h1, ?_⟩
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp [h1] at this
  omega

end

/-! ## The steps with `Atomic`'s clauses -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tp : BitVec 64}

/-- **The count's `lock incq`/`lock decq` is a step within `R` that reads in one piece** (`thread_start` 9, 60): as
`cnt_stepAt`, and from every view it reads one aligned span, the count's 8 bytes, and nothing else. -/
theorem cnt_stepA {K W Wa : BitVec 64 → Prop} {k j : Nat} {v : Sym}
    (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : (j = 9 ∧ v = .bin .add .W64 (.load 0 0 8) (.lit 1)) ∨ (j = 60 ∧ v = .bin .sub .W64 (.load 0 0 8) (.lit 1)))
    (hy : StartHyp Call Lg R tp K W) (hF : ∀ q, F q → ¬ InRange tp 8 q) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + j)) (hl : ¬ lib s.pc) (h15 : reg s.data .r15 = tp) (hf : Mapped s.data.dmem tp 8)
    (hnw : NoWrap tp 8) (hal : tp.toNat % 8 = 0) :
    Lift.StepA lib Call Spawn tb F Wa (InRange tp 8) R Lg s fun st ↦
      (st.pc = Host.addrOf (k + j + 1) ∧ (∀ r, reg st.data r = reg s.data r) ∧ st.data.df = s.data.df ∧
        ∃ d, R s.data.dmem d ∧
          WordAt st.data.dmem tp 8 (v.eval (envF tp 8 { s.data with dmem := d } 0)).toNat ∧
          Sym.FlagsOk (envF tp 8 { s.data with dmem := d } 0) (ThreadStart.tNext j ThreadStart.tCnt).flags
            st.data.status ∧ SameOutside d st.data.dmem (InRange tp 8)) ∧
      ∀ q, K q → ¬ InRange tp 8 q → st.data.dmem.get? q = s.data.dmem.get? q := by
  refine ⟨cnt_stepAt hp hj hy hF hpc hl h15 hf hnw, fun g d _ hd ↦ ?_⟩
  have hfd : Mapped d tp 8 := fun i hi ↦
    hy.mapped _ _ hd _ (.inr (LibcWitness.inRange_ofNat hi (by decide))) (hf i hi)
  have hone : stepS Host.exe (view s d) (OneSpan tp) := by
    obtain ⟨sd, spc⟩ := s
    simp only at hpc
    subst hpc h15
    exact ThreadStart.one_cnt hp (hj.imp (·.1) (·.1)) (m := { sd with dmem := d }) hnw hal hfd
  obtain ⟨h1, h2⟩ := DrainWalk.one_reads (Call := Call) (tb := tb) hl hone
  exact ⟨.inl h1, fun h ↦ absurd h hl, fun q hq ↦ h2 g q hq⟩

/-- **`DTORS`' load is a step within `R` that reads in one piece** (`thread_start` 24, 86): as `dtors_stepAt`, and
from every view it reads one aligned span, `DTORS`' 8 bytes, and nothing else. -/
theorem dtors_stepA {K W Wa : BitVec 64 → Prop} {k j : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : j = 24 ∨ j = 86) (hy : StartHyp Call Lg R tp K W) {s : MachineState} (hpc : s.pc = Host.addrOf (k + j))
    (hl : ¬ lib s.pc) (hf : Mapped s.data.dmem (addrOf dtorsKeyLabel) 8) (hnw : NoWrap (addrOf dtorsKeyLabel) 8)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) :
    Lift.StepA lib Call Spawn tb F Wa (InRange (addrOf dtorsKeyLabel) 8) R Lg s fun st ↦
      (st.pc = Host.addrOf (k + j + 1) ∧
        reg st.data .rdi = BitVec.ofNat 64 (wordOf st.data.dmem (addrOf dtorsKeyLabel) 8) ∧
        (∀ r, r ≠ .rdi → reg st.data r = reg s.data r) ∧ st.data.df = s.data.df ∧
        Mapped st.data.dmem (addrOf dtorsKeyLabel) 8 ∧
        ∃ d, R s.data.dmem d ∧ ∀ q, st.data.dmem.get? q = d.get? q) ∧
      ∀ q, K q → ¬ False → st.data.dmem.get? q = s.data.dmem.get? q := by
  refine ⟨dtors_stepAt hp hj hy hpc hl hf hnw, fun g d _ hd ↦ ?_⟩
  have hfd : Mapped d (addrOf dtorsKeyLabel) 8 := fun i hi ↦
    hy.mapped _ _ hd _ (.inl (LibcWitness.inRange_ofNat hi (by decide))) (hf i hi)
  have hone : stepS Host.exe (view s d) (OneSpan (addrOf dtorsKeyLabel)) := by
    obtain ⟨sd, spc⟩ := s
    simp only at hpc
    subst hpc
    exact ThreadStart.one_dtors hp hj (m := { sd with dmem := d }) hnw hal hfd
  obtain ⟨h1, h2⟩ := DrainWalk.one_reads (Call := Call) (tb := tb) hl hone
  exact ⟨.inl h1, fun h ↦ absurd h hl, fun q hq ↦ h2 g q hq⟩

end

/-! ## The count's step in the run -/

/-- A `lock`-prefixed instruction of any placed code drains the store buffer. -/
theorem flush_lock_at [Host] {code : List Directive} {k j : Nat} (hp : Placed code k) {as ow op e}
    (hj : code[j]? = some (.instr (.regular as ow (.lock op e)))) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) : FlushAt Host.exe st := by
  have hk := Cfg.placed_infix hp hj
  refine ⟨k + j, .regular as ow (.lock op e), Host.layout.size (k + j), by rw [Host.exe_getElem?, hk.cons.1]; rfl,
    ?_, hpc.symm, .inl ⟨_, _, rfl, rfl⟩⟩
  unfold Kraken.Layout.size
  rw [hk.cons.1]
  exact Host.layout.instrSize_pos _

/-- **`LibOffInstr` from the library's text** (`TextOk.off`): an instruction of placed code has bytes
(`instrSize_pos`), so at a place of the library it would be data, which an instruction is not. -/
theorem libOffInstr_of [Host] {lib : Int64 → Prop} (hT : TextOk lib) : LibOffInstr lib := by
  intro c k j i hp hj hl
  have hk := Cfg.placed_infix hp hj
  have hz : 0 < Host.layout.size (k + j) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  exact absurd (hT.off (k + j) (.instr i) hk.cons.1 hz hl) fun h ↦ h

/-- No place of the C library holds an instruction of placed code (`libOffInstr_of`). -/
theorem not_lib_at [Host] {lib : Int64 → Prop} (hlib : TextOk lib)
    {code : List Directive} {k j : Nat} (hp : Placed code k) {i : Instr} (hj : code[j]? = some (.instr i)) :
    ¬ lib (Host.addrOf (k + j)) :=
  libOffInstr_of hlib code k j i hp hj

/-- The state after the instruction of `code` at `j` from `S`, as `stepD` gives it (what `oneStep` checks). -/
def nextOf (code : List Directive) (j : Nat) (S : SState) : SState :=
  match code[j]? with
  | some d => match stepD d S with
    | some (S', _) => S'
    | none => S
  | none => S

/-- At a read-modify-write of the 8 bytes at `rb` plus `po`: those bytes alone. -/
def rmwAt (rb : Reg64) (po : Int) : SState := init [8] [(rb, .ptr 0 po)]

/-- **A read-modify-write of one word, checked by `oneStep`** (`code` at `j`, its state after `S'`): the word at `a`,
which `rb` holds less `po`, is written `v`, its value on the memory before; so it reads in one step from any memory
`m` where the word is mapped, writes only the word, keeps the registers and the direction flag, and its flags are
`S'`'s on `m`. -/
structure RmwStep (code : List Directive) (j : Nat) (rb : Reg64) (po : Int) (v : Sym) : Prop where
  one : DrainWalk.oneStep code j (rmwAt rb po) (nextOf code j (rmwAt rb po)) = true
  mem : (nextOf code j (rmwAt rb po)).mem = [⟨0, 0, 8, v⟩]
  base : (nextOf code j (rmwAt rb po)).reg rb = some (.ptr 0 po)
  rest : ∀ r, r ≠ rb → (nextOf code j (rmwAt rb po)).reg r = some (.reg r)

/-- **A read-modify-write of one word as ONE step from any memory** `m` where the word at `a` (`rb` less `po`) is
mapped: the word is `v`'s value, no other byte changed, the registers and the direction flag kept, the flags as
the step's state gives them. -/
theorem rmw_step [Host] {code : List Directive} {k j : Nat} {rb : Reg64} {po : Int} {v : Sym} (hp : Placed code k)
    (hs : RmwStep code j rb po v) {m : MachineData} {a : BitVec 64} (hb : reg m rb = a + BitVec.ofInt 64 po)
    (hf : Mapped m.dmem a 8) (hnw : NoWrap a 8) :
    step1Acc (fun _ ↦ True) (InRange a 8) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧ WordAt st.data.dmem a 8 (v.eval (envF a 8 m 0)).toNat ∧
      SameOutside m.dmem st.data.dmem (InRange a 8) ∧ (∀ r, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      FlagsOk (envF a 8 m 0) (nextOf code j (rmwAt rb po)).flags st.data.status := by
  have hn : (8 : Nat) ≤ 2 ^ 64 := by decide
  have hm : Match (envF a 8 m 0) (rmwAt rb po) m := match_ofMachine ⟨rfl, trivial⟩ ⟨hb, trivial⟩ trivial trivial trivial
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial)
    (Env.wr_sub (env := envF a 8 m 0) (Wr := InRange a 8) fun r b n h _ ↦ envF_in hn r b n h)
    (Kraken.Effects.AllAcc.post (fun st ⟨hs', hpc⟩ ↦ ?_)
      (DrainWalk.oneStep_sound hp hs.one (envF_wf hf hnw 0).toWFRo hm))
  refine ⟨hpc, word_of_wrv hs.mem hs', fun q hq ↦ ?_, fun r ↦ ?_, hs'.df, hs'.flags⟩
  · exact hs'.outside q fun r b n hb ↦ by
      match r, hb with
      | 0, hb => cases hb; exact outside_one hq
      | _ + 1, hb => simp at hb
  · by_cases hr : r = rb
    · subst hr; exact (hs'.regs _ _ hs.base).trans hb.symm
    · exact hs'.regs r (.reg r) (hs.rest r hr)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tp : BitVec 64}

/-- **A read-modify-write of one word is a step within `R` that reads in one piece** (`RmwStep`, the word at `a`,
`rb` less `po`, which `R` keeps mapped, `hmapR`, and which the step reads as one aligned span from every view,
`hone`): it reads only the word, writes only the word (none of `F`), and stands at the next directive with the
registers and the direction flag kept, the bytes of `K` outside the word as the thread's own memory held them. The
word's value is the run's business (`rmw_mem`). -/
theorem rmw_stepA {K W Wa : BitVec 64 → Prop} {code : List Directive} {k j : Nat} {rb : Reg64} {po : Int} {v : Sym}
    (hp : Placed code k) (hrs : RmwStep code j rb po v) (hy : StartHyp Call Lg R tp K W) {a : BitVec 64}
    (hF : ∀ q, F q → ¬ InRange a 8 q) {s : MachineState} (hpc : s.pc = Host.addrOf (k + j)) (hl : ¬ lib s.pc)
    (hb : reg s.data rb = a + BitVec.ofInt 64 po) (hnw : NoWrap a 8)
    (hmapR : ∀ d, R s.data.dmem d → Mapped d a 8)
    (hone : ∀ d, Mapped d a 8 → stepS Host.exe (X64.view s d) (OneSpan a)) :
    Lift.StepA lib Call Spawn tb F Wa (InRange a 8) R Lg s fun st ↦
      (st.pc = Host.addrOf (k + j + 1) ∧ (∀ r, reg st.data r = reg s.data r) ∧ st.data.df = s.data.df ∧
        Mapped st.data.dmem a 8) ∧
      ∀ q, K q → ¬ InRange a 8 q → st.data.dmem.get? q = s.data.dmem.get? q := by
  refine ⟨view_stepAt (Wr := InRange a 8) (wl := DrainWalk.bytesOf a 8) hy (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hl
    fun d hd ↦ ?_, fun g d _ hd ↦ ?_⟩
  · have h := rmw_step (m := { s.data with dmem := d }) hp hrs hb (hmapR d hd) hnw
    rw [← hpc] at h
    exact Kraken.Effects.AllAcc.post (fun st ⟨h1, h2, h3, h4, h5, _⟩ ↦ ⟨⟨h1, h4, h5, h2.1⟩, h3⟩) h
  · obtain ⟨h1, h2⟩ := DrainWalk.one_reads (Call := Call) (tb := tb) hl (hone d (hmapR d hd))
    exact ⟨.inl h1, fun h ↦ absurd h hl, fun q hq ↦ h2 g q hq⟩

/-- **A `lock`-prefixed read-modify-write of one word in the run** (`RmwStep`; the word at `a`, `rb` less `po`):
thread `i`'s step finds its buffer empty and leaves it so, so its view is memory before and after; the word goes to
`v`'s value on memory, no other byte of memory changes, the thread's registers stay, its flags are the step's, and
it stands at the next directive. -/
theorem rmw_mem (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffInstr lib) {code : List Directive} {k j : Nat} {rb : Reg64}
    {po : Int} {v : Sym} (hp : Placed code k) {as ow op e}
    (hc : code[j]? = some (.instr (.regular as ow (.lock op e)))) (hrs : RmwStep code j rb po v)
    {a : BitVec 64} {i : Nat} {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + j)) (hb : reg t.st.data rb = a + BitVec.ofInt 64 po)
    (hmap : Mapped (S.view (arch lib Call Spawn) i) a 8) (hnw : NoWrap a 8) :
    S.buf i = [] ∧ S'.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + j + 1) ∧
      (∀ r, reg l.data r = reg t.st.data r) ∧
      Sym.FlagsOk (envF a 8 { t.st.data with dmem := S.mem } 0) (nextOf code j (rmwAt rb po)).flags
        l.data.status ∧
      WordAt S'.mem a 8 (v.eval (envF a 8 { t.st.data with dmem := S.mem } 0)).toNat ∧
      SameOutside S.mem S'.mem (InRange a 8) := by
  have hl : ¬ lib t.st.pc := hpc ▸ hlib code k j _ hp hc
  obtain ⟨hb0, hb1⟩ := DrainWalk.step_drains hsys hsp h ht hr hl (flush_lock_at hp hc hpc)
  have hv0 : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb1]
  rw [hv0] at hmap
  let E := envF a 8 { t.st.data with dmem := S.mem } 0
  let P : MachineState → Prop := fun st ↦ st.pc = Host.addrOf (k + j + 1) ∧ (∀ r, reg st.data r = reg t.st.data r) ∧
    Sym.FlagsOk E (nextOf code j (rmwAt rb po)).flags st.data.status ∧
    WordAt st.data.dmem a 8 (v.eval E).toNat ∧ SameOutside S.mem st.data.dmem (InRange a 8)
  have hs : Lift.StepAt lib Call Spawn t.tb (fun _ ↦ False) (· = ·) (fun _ ↦ True) (X64.view t.st S.mem) P := by
    refine Lift.stepAt_any hl fun d hd ↦ ?_
    subst hd
    have hacc := rmw_step hp hrs (m := { t.st.data with dmem := S.mem }) hb hmap hnw
    rw [← hpc] at hacc
    exact stepS.mono (fun st _ _ ⟨⟨h1, h2, h3, h4, _, h6⟩, _⟩ ↦ ⟨⟨⟨h1, h4, h6, h2, h3⟩, rfl, fun _ h ↦ h.elim,
      fun _ _ _ _ h ↦ h⟩, changed_of _ fun a _ hne ↦
        DrainWalk.mem_bytesOf (Classical.byContradiction fun hc ↦ hne (h3 a hc).symm)⟩)
      (stepS_of_step1Acc hacc)
  have hat : Lift.At (· = ·) t (S.view (arch lib Call Spawn) i) (X64.view t.st S.mem) := by
    rw [hv0]; exact ⟨rfl, rfl⟩
  obtain ⟨-, hmv⟩ := Lift.can_step hsys hsp ht rfl hr hat trivial hs
  obtain ⟨l, hl', -, ⟨m₁, ⟨hpc₁, hreg₁, hfl₁, hw₁, hso₁⟩, hm₁, heq⟩, -⟩ := hmv S' h trivial
  have hm₁' : m₁.dmem = S'.mem := hm₁.trans hv1
  refine ⟨hb0, hb1, l, hl', hpc₁, fun r ↦ ?_, ?_, hm₁' ▸ hw₁, hm₁' ▸ hso₁⟩
  · have := congrArg (fun m : MachineData ↦ reg m r) heq
    exact this.trans (hreg₁ r)
  · have := congrArg (fun m : MachineData ↦ m.status) heq
    simp only at this
    rw [this]
    exact hfl₁

end

/-! ## The instances: `thread_start` 9, 60 and the loop head's 27, 39 -/

section
open ProverX64V3Clmul.Pool

theorem code27 : Closure0Closure1Closure12.code[27]? = some ⸨dir| lock incq -16(%rax) ⸩ := by decide +kernel
theorem code39 : Closure0Closure1Closure12.code[39]? = some ⸨dir| lock decq (%rdi) ⸩ := by decide +kernel

/-- The `lock incq` of the handle's count: its value one more, its flags those `cnt_inc` reads. -/
abbrev IncStep (code : List Directive) (j : Nat) (rb : Reg64) (po : Int) : Prop :=
  RmwStep code j rb po (.bin .add .W64 (.load 0 0 8) (.lit 1)) ∧
    (nextOf code j (rmwAt rb po)).flags.zf = some (.cmp .eq .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1)) (.lit 0)) ∧
    (nextOf code j (rmwAt rb po)).flags.sf = some (.msb .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1))) ∧
    (nextOf code j (rmwAt rb po)).flags.of = some (.cmp .incV .W64 (.load 0 0 8) (.load 0 0 8))

/-- The `lock decq` of the handle's count: its value one less, its ZF the one `cnt_dec` reads. -/
abbrev DecStep (code : List Directive) (j : Nat) (rb : Reg64) (po : Int) : Prop :=
  RmwStep code j rb po (.bin .sub .W64 (.load 0 0 8) (.lit 1)) ∧
    (nextOf code j (rmwAt rb po)).flags.zf = some (.cmp .eq .W64 (.bin .sub .W64 (.load 0 0 8) (.lit 1)) (.lit 0))

theorem incStep9 : IncStep ThreadStart.code 9 .r15 0 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl, rfl, rfl⟩
theorem decStep60 : DecStep ThreadStart.code 60 .r15 0 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl⟩
theorem incStep27 : IncStep Closure0Closure1Closure12.code 27 .rax 16 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl, rfl, rfl⟩
theorem decStep39 : DecStep Closure0Closure1Closure12.code 39 .rdi 0 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl⟩

/-- **The loop head's `lock incq` reads one aligned span of 8 bytes** (27), the count's at RAX less 16 (RAX is
`CURRENT`'s word, the handle plus 16). -/
theorem one_inc27 [Host] {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {m : MachineData}
    {a : BitVec 64} (ha : reg m .rax = a + BitVec.ofInt 64 16) (hn : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0)
    (hmap : Mapped m.dmem a 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + 27)⟩ (OneSpan a) := by
  obtain ⟨v, hv⟩ := LibcWitness.loadInt_mapped hmap
  have hk := Cfg.placed_infix hp code27
  refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Reg64s.get64,
    BitVec.toAddressSize, BitVec.signed, DrainWalk.take_64_self, DrainWalk.addr_disp, MachineData.rmw,
    Kraken.Effects.rmw]
  have hae : m.regs.rax.toBitVec + (-16 : Int64).toBitVec = a := by
    rw [show m.regs.rax.toBitVec = reg m .rax from rfl, ha, BitVec.add_assoc,
      show BitVec.ofInt 64 16 + (-16 : Int64).toBitVec = 0#64 by decide, BitVec.add_zero]
  rw [hae]
  refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ allS_write hn (by decide) fun _ ↦ ?_)
  simp only [show Width.W64.bytes = 8 from rfl, hv]
  exact one_whole h1 h2 hal hn

end

/-! ## `lazy_init`'s install of `DTORS` (30) -/

/-- **`lazy_init`'s `lock cmpxchgq` reads one aligned span of 8 bytes**, `DTORS`'. -/
theorem one_cas30 [Host] {k : Nat} (hp : Placed LazyKeyLazyInit.code k) {m : MachineData}
    (hn : (addrOf dtorsKeyLabel).toNat + 8 ≤ 2 ^ 64) (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (hmap : Mapped m.dmem (addrOf dtorsKeyLabel) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + 30)⟩ (OneSpan (addrOf dtorsKeyLabel)) := by
  obtain ⟨v, hv⟩ := LibcWitness.loadInt_mapped hmap
  have hk := Cfg.placed_infix hp LazyInit.casD_at
  refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
  simp only [LazyInit.casD, LazyInit.casAddr, Directive.interp, Instr.interp, Operation.interp, MachineData.linear, MachineData.linearAt, AddrExpr.interp,
    ConstExpr.interp!, ThreadStart.rip_at, MachineData.rmw, Kraken.Effects.rmw]
  rw [show (Kraken.label! LazyInit.dtorsLabel).toBitVec = addrOf dtorsKeyLabel from rfl]
  refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ allS_write hn (by decide) fun _ ↦ ?_)
  simp only [show Width.W64.bytes = 8 from rfl, hv]
  split <;> exact one_whole h1 h2 hal hn

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tp : BitVec 64}

/-- **`lazy_init`'s install is a step within `R` that reads in one piece** (30): from every view it reads and writes
`DTORS`' 8 bytes alone (`cas30`), which are none of `F`, in one aligned span; the bytes of `K` off `DTORS` as the
thread's own memory held them. Its outcome is the run's business (`cas_mem`). -/
theorem cas_stepA {K W Wa : BitVec 64 → Prop} {k : Nat} (hp : Placed LazyKeyLazyInit.code k)
    (hy : StartHyp Call Lg R tp K W) (hF : ∀ q, F q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + 30)) (hl : ¬ lib s.pc) (hf : Mapped s.data.dmem (addrOf dtorsKeyLabel) 8)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) :
    Lift.StepA lib Call Spawn tb F Wa (InRange (addrOf dtorsKeyLabel) 8) R Lg s fun st ↦
      st.pc = Host.addrOf (k + 30 + 1) ∧
        ∀ q, K q → ¬ InRange (addrOf dtorsKeyLabel) 8 q → st.data.dmem.get? q = s.data.dmem.get? q := by
  have hn : (addrOf dtorsKeyLabel).toNat + 8 ≤ 2 ^ 64 := by have := (addrOf dtorsKeyLabel).isLt; omega
  have hfd : ∀ d, R s.data.dmem d → Mapped d (addrOf dtorsKeyLabel) 8 := fun d hd i hi ↦
    hy.mapped _ _ hd _ (.inl (LibcWitness.inRange_ofNat hi (by decide))) (hf i hi)
  refine ⟨view_stepAt (Wr := InRange (addrOf dtorsKeyLabel) 8) (wl := DrainWalk.bytesOf (addrOf dtorsKeyLabel) 8)
    hy (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hl fun d hd ↦ ?_, fun g d _ hd ↦ ?_⟩
  · have h := LazyInit.cas30 (m := { s.data with dmem := d }) hp hn (hfd d hd)
    rw [← hpc] at h
    refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ h ↦ h) (h.post fun st ⟨h1, _, hc⟩ ↦ ⟨h1, ?_⟩)
    rcases hc with ⟨-, -, -, hso, -⟩ | ⟨-, -, hm, -, -⟩
    · exact hso
    · exact fun q _ ↦ by rw [hm]
  · have hone : stepS Host.exe (view s d) (OneSpan (addrOf dtorsKeyLabel)) := by
      obtain ⟨sd, spc⟩ := s
      simp only at hpc
      subst hpc
      exact one_cas30 hp (m := { sd with dmem := d }) hn hal (hfd d hd)
    obtain ⟨h1, h2⟩ := DrainWalk.one_reads (Call := Call) (tb := tb) hl hone
    exact ⟨.inl h1, fun h ↦ absurd h hl, fun q hq ↦ h2 g q hq⟩

/-- **`lazy_init`'s install in the run** (30): a `lock` step, so thread `i` finds its buffer empty and leaves it so,
its view memory before and after. On memory it is `cas30`: where `DTORS` held RAX it now holds RDI, ZF set, the
registers kept, no other byte changed; where not, memory is as it was, RAX the word, ZF clear, the other registers
kept. The thread stands at 31, the direction flag kept. -/
theorem cas_mem (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib) {k : Nat} (hp : Placed LazyKeyLazyInit.code k) {i : Nat}
    {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 30)) (hmap : Mapped (S.view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8)
    (hn : (addrOf dtorsKeyLabel).toNat + 8 ≤ 2 ^ 64) :
    S.buf i = [] ∧ S'.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + 30 + 1) ∧
      l.data.df = t.st.data.df ∧ SameOutside S.mem S'.mem (InRange (addrOf dtorsKeyLabel) 8) ∧
      ((wordOf S.mem (addrOf dtorsKeyLabel) 8 = (reg t.st.data .rax).toNat ∧ l.data.status.zf = true ∧
          (∀ r, reg l.data r = reg t.st.data r) ∧
          WordAt S'.mem (addrOf dtorsKeyLabel) 8 (reg t.st.data .rdi).toNat) ∨
        (wordOf S.mem (addrOf dtorsKeyLabel) 8 ≠ (reg t.st.data .rax).toNat ∧ l.data.status.zf = false ∧
          S'.mem = S.mem ∧ reg l.data .rax = BitVec.ofNat 64 (wordOf S.mem (addrOf dtorsKeyLabel) 8) ∧
          ∀ r, r ≠ .rax → reg l.data r = reg t.st.data r)) := by
  have hl : ¬ lib t.st.pc := hpc ▸ not_lib_at hlib hp LazyInit.casD_at
  obtain ⟨hb0, hb1⟩ := DrainWalk.step_drains hsys hsp h ht hr hl (flush_lock_at hp LazyInit.casD_at hpc)
  have hv0 : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb1]
  rw [hv0] at hmap
  let D := addrOf dtorsKeyLabel
  let P : MachineState → Prop := fun st ↦ st.pc = Host.addrOf (k + 30 + 1) ∧ st.data.df = t.st.data.df ∧
    SameOutside S.mem st.data.dmem (InRange D 8) ∧
    ((wordOf S.mem D 8 = (reg t.st.data .rax).toNat ∧ st.data.status.zf = true ∧
        (∀ r, reg st.data r = reg t.st.data r) ∧ WordAt st.data.dmem D 8 (reg t.st.data .rdi).toNat) ∨
      (wordOf S.mem D 8 ≠ (reg t.st.data .rax).toNat ∧ st.data.status.zf = false ∧ st.data.dmem = S.mem ∧
        reg st.data .rax = BitVec.ofNat 64 (wordOf S.mem D 8) ∧ ∀ r, r ≠ .rax → reg st.data r = reg t.st.data r))
  have hs : Lift.StepAt lib Call Spawn t.tb (fun _ ↦ False) (· = ·) (fun _ ↦ True) (X64.view t.st S.mem) P := by
    refine Lift.stepAt_any hl fun d hd ↦ ?_
    subst hd
    have hacc := LazyInit.cas30 hp (m := { t.st.data with dmem := S.mem }) hn hmap
    rw [← hpc] at hacc
    refine stepS.mono (fun st _ _ ⟨⟨h1, h2, hc⟩, _⟩ ↦ ?_) (stepS_of_step1Acc hacc)
    have hso : SameOutside S.mem st.data.dmem (InRange D 8) := by
      rcases hc with ⟨-, -, -, hso, -⟩ | ⟨-, -, hm, -, -⟩
      · exact hso
      · exact fun q _ ↦ by rw [hm]
    refine ⟨⟨⟨h1, h2, hso, hc.imp (fun ⟨a, b, c, _, e⟩ ↦ ⟨a, b, c, e⟩) id⟩, rfl, fun _ h ↦ h.elim,
      fun _ _ _ _ h ↦ h⟩, changed_of _ fun a _ hne ↦
        DrainWalk.mem_bytesOf (Classical.byContradiction fun hc ↦ hne (hso a hc).symm)⟩
  have hat : Lift.At (· = ·) t (S.view (arch lib Call Spawn) i) (X64.view t.st S.mem) := by
    rw [hv0]; exact ⟨rfl, rfl⟩
  obtain ⟨-, hmv⟩ := Lift.can_step hsys hsp ht rfl hr hat trivial hs
  obtain ⟨l, hl', -, ⟨m₁, ⟨hpc₁, hdf₁, hso₁, hc₁⟩, hm₁, heq⟩, -⟩ := hmv S' h trivial
  have hm₁' : m₁.dmem = S'.mem := hm₁.trans hv1
  have hreg : ∀ r, reg l.data r = reg m₁ r := fun r ↦ by
    have h := congrArg (fun m : MachineData ↦ reg m r) heq
    exact h
  have hzf : l.data.status.zf = m₁.status.zf := by
    have h := congrArg (fun m : MachineData ↦ m.status.zf) heq
    exact h
  have hdf : l.data.df = m₁.df := by
    have h := congrArg (fun m : MachineData ↦ m.df) heq
    exact h
  refine ⟨hb0, hb1, l, hl', hpc₁, hdf.trans hdf₁, hm₁' ▸ hso₁, ?_⟩
  rcases hc₁ with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl ⟨h1, hzf.trans h2, fun r ↦ (hreg r).trans (h3 r), hm₁' ▸ h4⟩
  · exact .inr ⟨h1, hzf.trans h2, hm₁'.symm.trans h3, (hreg .rax).trans h4, fun r hr ↦ (hreg r).trans (h5 r hr)⟩

end

end ProverAsm.Threads.Start
