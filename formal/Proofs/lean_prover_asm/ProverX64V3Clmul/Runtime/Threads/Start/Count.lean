import ProverX64V3Clmul.Runtime.Threads.Start.Lift
import ProverX64V3Clmul.Runtime.Threads.Drain.Piece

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
    simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interp, ConstExpr.interp!, Reg64s.get64,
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
    MachineData.load, AddrExpr.interp, ConstExpr.interp!, rip_at]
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

/-- **The count after the `lock incq` from `x`** (9): `x + 1`, and below `2 ^ 63 - 1` no overflow (SF = OF) and not
zero (ZF clear), so `inc_run` goes on to `CURRENT`'s address (14). -/
theorem cnt_inc {m : MachineData} {tp : BitVec 64} {x : Nat} (hx : WordAt m.dmem tp 8 x) (hlt : x + 1 < 2 ^ 63)
    {st : StatusFlags} (hfl : FlagsOk (envF tp 8 m 0) (ThreadStart.tNext 9 ThreadStart.tCnt).flags st) :
    ((Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval (envF tp 8 m 0)).toNat = x + 1 ∧ st.sf = st.of ∧
      st.zf = false := by
  rw [hfl.2.2.1 (.msb .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1))) rfl,
    hfl.2.2.2 (.cmp .incV .W64 (.load 0 0 8) (.load 0 0 8)) rfl,
    hfl.2.1 (.cmp .eq .W64 (.bin .add .W64 (.load 0 0 8) (.lit 1)) (.lit 0)) rfl]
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

/-- **The count after the `lock decq` from `x`** (60): `x - 1`, and from `2` or more not zero (ZF clear), so
`drop_run` goes on to `free` of the box (66), not to `drop_slow`. -/
theorem cnt_dec {m : MachineData} {tp : BitVec 64} {x : Nat} (hx : WordAt m.dmem tp 8 x) (h2 : 2 ≤ x)
    {st : StatusFlags} (hfl : FlagsOk (envF tp 8 m 0) (ThreadStart.tNext 60 ThreadStart.tCnt).flags st) :
    ((Sym.bin .sub .W64 (.load 0 0 8) (.lit 1)).eval (envF tp 8 m 0)).toNat = x - 1 ∧ st.zf = false := by
  rw [hfl.2.1 (.cmp .eq .W64 (.bin .sub .W64 (.load 0 0 8) (.lit 1)) (.lit 0)) rfl]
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
            st.data.status) ∧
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
        Mapped st.data.dmem (addrOf dtorsKeyLabel) 8) ∧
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

/-- No place of the C library holds an instruction of placed code. -/
theorem not_lib_at [Host] {lib : Int64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {code : List Directive} {k j : Nat} (hp : Placed code k) {i : Instr} (hj : code[j]? = some (.instr i)) :
    ¬ lib (Host.addrOf (k + j)) := fun hl ↦ by
  have hk := Cfg.placed_infix hp hj
  obtain ⟨pre, h1, -⟩ := Host.directivesAtAddress_addrOf hk.cons.1 (DrainWalk.size_pos hk ⟨_, rfl⟩)
  have h2 := h1.symm.trans (hlib _ hl)
  simp at h2

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The count's `lock incq`/`lock decq` in the run** (`thread_start` 9, 60; R15 the handle `tp`): thread `i`'s step
finds its buffer empty and leaves it so, so its view is memory before and after; the count goes to `v`'s value on
memory (the word `x` to `x ± 1`: `cnt_inc`, `cnt_dec`), no other byte of memory changes, the thread's registers stay,
its flags are the step's, and it stands at the next directive. -/
theorem cnt_mem (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {k j : Nat} {v : Sym}
    (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : (j = 9 ∧ v = .bin .add .W64 (.load 0 0 8) (.lit 1)) ∨ (j = 60 ∧ v = .bin .sub .W64 (.load 0 0 8) (.lit 1)))
    {tp : BitVec 64} {i : Nat} {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + j)) (h15 : reg t.st.data .r15 = tp)
    (hmap : Mapped (S.view (arch lib Call Spawn) i) tp 8) (hnw : NoWrap tp 8) :
    S.buf i = [] ∧ S'.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + j + 1) ∧
      (∀ r, reg l.data r = reg t.st.data r) ∧
      Sym.FlagsOk (envF tp 8 { t.st.data with dmem := S.mem } 0) (ThreadStart.tNext j ThreadStart.tCnt).flags
        l.data.status ∧
      WordAt S'.mem tp 8 (v.eval (envF tp 8 { t.st.data with dmem := S.mem } 0)).toNat ∧
      SameOutside S.mem S'.mem (InRange tp 8) := by
  have hcode : ∃ as ow op e, ProverX64V3Clmul.Runtime.ThreadStart.code[j]? =
      some (.instr (.regular as ow (.lock op e))) := by
    rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, _, _, _, ThreadStart.code9⟩
    · exact ⟨_, _, _, _, ThreadStart.code60⟩
  obtain ⟨as, ow, op, e, hc⟩ := hcode
  have hl : ¬ lib t.st.pc := hpc ▸ not_lib_at hlib hp hc
  obtain ⟨hb0, hb1⟩ := DrainWalk.step_drains hsys hsp h ht hr hl (flush_lock_at hp hc hpc)
  have hv0 : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb1]
  rw [hv0] at hmap
  let E := envF tp 8 { t.st.data with dmem := S.mem } 0
  let P : MachineState → Prop := fun st ↦ st.pc = Host.addrOf (k + j + 1) ∧ (∀ r, reg st.data r = reg t.st.data r) ∧
    Sym.FlagsOk E (ThreadStart.tNext j ThreadStart.tCnt).flags st.data.status ∧
    WordAt st.data.dmem tp 8 (v.eval E).toNat ∧ SameOutside S.mem st.data.dmem (InRange tp 8)
  have hs : Lift.StepAt lib Call Spawn t.tb (fun _ ↦ False) (· = ·) (fun _ ↦ True) (X64.view t.st S.mem) P := by
    refine Lift.stepAt_any hl fun d hd ↦ ?_
    subst hd
    have hacc := ThreadStart.cnt_step hp hj (m := { t.st.data with dmem := S.mem }) h15 hmap hnw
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

end ProverAsm.Threads.Start
