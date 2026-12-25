module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Runtime.LibcWitness.Confine
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.Hole

open Kraken.X64 (Operation)

/-!
# The witness's `drain` around its one claim

`SpecOrStop.apply`, `SpecOrStopIn.apply`: a call site of a contract that may stop.

`drain_call`: with the counter below the task count, the witness's `drain` loads the job's environment, its vtable and the
trampoline (the vtable's `call` slot), takes 8 bytes of stack and calls the trampoline (`call_rax`, stepped by Kraken's
semantics: the target is no label) on the range `[c, n)` as worker `0`; when that run returns, `drain` returns.

OPEN: `drain`'s contract (`DrainSpecMachine`) on this host. PoolWitness proved it for the machine of v3-rc12; its form
for the pool's machine of today is F1Stack's, with `Together.lean`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

section
variable [Host] {k : Nat}

/-- A call site of a contract that may stop only in `Stp`, as `Spec.apply`. -/
theorem SpecOrStopIn.apply {Stp : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStopIn Stp entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ (AtStop st ∧ Stp st)) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- **From a set of stops to `SpecOrStopIn`**: a run that returns or ends in `stop`, a set of states at stop
entries, as the pool's contract states its stops. -/
theorem SpecOrStopIn.of_stop {stop : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hstop : ∀ st, stop st → AtStop st)
    (h : ∀ m, P m → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ stop st)
      ⟨m, entry⟩) : SpecOrStopIn stop entry P Q :=
  fun m hm ↦ (h m hm).mono fun st h' ↦ h'.imp_right fun hs ↦ ⟨hstop st hs, hs⟩

/-- **From `SpecOrStopIn` to a set of stops** that holds each stop of `Stp`; `fun st ↦ AtStop st ∧ Stp st` is
the least one. -/
theorem SpecOrStopIn.to_stop {Stp stop : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStopIn Stp entry P Q)
    (hstop : ∀ st, AtStop st → Stp st → stop st) : ∀ m, P m → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ stop st) ⟨m, entry⟩ :=
  fun m hm ↦ (h m hm).mono fun st h' ↦ h'.imp_right fun hs ↦ hstop st hs.1 hs.2

/-- A call site of a contract that may stop, as `Spec.apply`. -/
theorem SpecOrStop.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStop entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- `callq *%rax`, one step of Kraken's semantics: to the address in RAX, the return address pushed. -/
theorem call_rax {j : Nat} (hk : drt.IsInfixAt Host.prog j) (s : MachineData) (hm : Mapped s.dmem (rspOf s - 8#64) 8)
    {post : MachineState → Prop}
    (h : ∀ m0 : MachineData, rspOf m0 = rspOf s - 8#64 → (∀ r, r ≠ .rsp → reg m0 r = reg s r) → m0.df = s.df →
      Fr (InRange (rspOf s - 8#64) 8) s.dmem m0.dmem → retOf m0 = Host.addrOf (j + 1) →
      post ⟨m0, Int64.ofBitVec (s.regs.get64 .rax)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf j⟩ := by
  apply Host.eventually_of_interp (p := []) hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All]
  rw [get_low, low_W64]
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  have hb : (Width.W64.bytesv : BitVec 64) = 8#64 := by decide
  have h8 : Width.W64.bytes = 8 := rfl
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? s.dmem (rspOf s - 8#64) 8 hm)
  rw [hb, h8]
  dsimp only
  rw [show Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8 = some i from hi]
  refine h _ ?_ (fun r hr => ?_) rfl ⟨fun p hp => ?_, fun p hp => isSome_storeInt _ _ (by decide) hp⟩ ?_
  · show (s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64)).get64 .rsp = _
    exact get64_set64_self _ _ _
  · exact get64_set64_ne _ _ (Ne.symm hr)
  · exact get?_storeInt_out _ (by decide) (Nat.le_of_not_lt hp)
  · let x : BitVec 64 := (Host.addrOf (j + 1)).toBitVec
    refine (retOf_of_loadInt (x := x) ?_).trans (Int64.ofBitVec_toBitVec _)
    refine (congrArg (fun a => Mem.loadInt (Mem.storeInt s.dmem (rspOf s - 8#64) 8 x.toInt) a 8)
      (by
        show (s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64)).get64 .rsp = _
        exact get64_set64_self _ _ _)).trans ?_
    refine (loadInt_of_get? _ _ 8 (fun i => byteOf x (0 + i)) fun i hi => ?_).trans ?_
    · have e : (rspOf s - 8#64 + BitVec.ofNat 64 i - (rspOf s - 8#64)).toNat = i := by bv_omega
      have h1 := get?_storeInt s.dmem (rspOf s - 8#64) (rspOf s - 8#64 + BitVec.ofNat 64 i) 8 x.toInt (Nat.le_refl _)
      rw [e, ite_eq_left hi] at h1
      have h2 := toBytes_setWidth x 8 i hi
      rw [show x.setWidth (8 * 8) = x from BitVec.setWidth_eq _] at h2
      rw [Nat.zero_add, ← h2, ← h1]
      rfl
    · rw [ofBytes_byteOf]
      have := x.isLt
      congr 2
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega

/-- **`drain`'s run up to its claim**: with no task left, at its `retq`; else at its call of the trampoline, 8 bytes below the
entry's stack pointer, the trampoline's arguments in place and memory as at the entry. -/
theorem drain_head (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m : MachineData}
    (hpre : DrainPre S T job cell c w0 m) :
    Eventually (step1 Host.exe) (fun st => st.data.df = false ∧ st.data.dmem = m.dmem ∧ Saved m st.data ∧
      ((st.pc = Host.addrOf (k + off 55) ∧ reg st.data .rsp = rspOf m ∧ job.tasks ≤ c) ∨
      (st.pc = Host.addrOf (k + off 65) ∧ reg st.data .rsp = rspOf m - 8#64 ∧ c < job.tasks ∧
        reg st.data .rax = job.entry.toBitVec ∧ reg st.data .rdi = job.data ∧
        (reg st.data .rsi).toNat = c ∧ (reg st.data .rdx).toNat = job.tasks)))
      ⟨m, Kraken.label! drainLabel⟩ := by
  obtain ⟨-, -, -, hnwP, hc, ⟨-, hjd, hjv, hjt, hje, hnwV⟩, -, -, hdf0⟩ := hpre
  have hP : (reg m .rdi).toNat + 640 ≤ 2 ^ 64 := hnwP
  have hV : job.vtable.toNat + 48 ≤ 2 ^ 64 := hnwV
  have hcl : c < 2 ^ 64 := by rw [← hc.2]; exact wordOf_lt _ _
  have htl : job.tasks < 2 ^ 64 := by rw [← hjt.2]; exact wordOf_lt _ _
  rw [show Kraken.label! drainLabel = Host.addrOf (k + off 51) from lbl hp rfl]
  suffices hpre' : Eventually (step1 Host.exe) (fun st => st.data.dmem = m.dmem ∧ Saved m st.data ∧
      ((st.pc = Host.addrOf (k + off 55) ∧ reg st.data .rsp = rspOf m ∧ job.tasks ≤ c) ∨
      (st.pc = Host.addrOf (k + off 65) ∧ reg st.data .rsp = rspOf m - 8#64 ∧ c < job.tasks ∧
        reg st.data .rax = job.entry.toBitVec ∧ reg st.data .rdi = job.data ∧
        (reg st.data .rsi).toNat = c ∧ (reg st.data .rdx).toNat = job.tasks))) ⟨m, Host.addrOf (k + off 51)⟩ from
    (hpre'.dfKept hdf).mono fun _ ⟨h, hd⟩ => ⟨hd.trans hdf0, h⟩
  -- `dr0`: the counter and the task count.
  have hp128 : (reg m .rdi + 128#64).toNat = (reg m .rdi).toNat + 128 := toNat_add_ofNat _ _ (by omega)
  have hp512 : (reg m .rdi + 512#64).toNat = (reg m .rdi).toNat + 512 := toNat_add_ofNat _ _ (by omega)
  have hjob : Mapped m.dmem (reg m .rdi + 512#64) 24 := fun i hi => by
    rw [addr_add]
    by_cases h8 : i < 8
    · have := hjd.1 i h8
      rwa [show BitVec.ofNat 64 poolJob = 512#64 from rfl, addr_add] at this
    by_cases h16 : i < 16
    · have := hjv.1 (i - 8) (by omega)
      rwa [show BitVec.ofNat 64 (poolJob + 8) = 520#64 from rfl, addr_add,
        show 520 + (i - 8) = 512 + i by omega] at this
    · have := hjt.1 (i - 16) (by omega)
      rwa [show BitVec.ofNat 64 (poolJob + 16) = 528#64 from rfl, addr_add,
        show 528 + (i - 16) = 512 + i by omega] at this
  let env0 := Env.ofMachine m [(reg m .rdi + 128#64, 8), (reg m .rdi + 512#64, 24)]
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨hc.1, ?_⟩, ⟨hjob, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · show (reg m .rdi + 128#64).toNat + 8 ≤ 2 ^ 64
      rw [hp128]; omega
    · show (reg m .rdi + 512#64).toNat + 24 ≤ 2 ^ 64
      rw [hp512]; omega
    · show (reg m .rdi + 128#64).toNat + 8 ≤ (reg m .rdi + 512#64).toNat ∨ _
      rw [hp128, hp512]; omega
  have hm0 : Match env0 sDr0 m := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq],
     by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, BitVec.add_assoc], trivial⟩
  refine exec_then (blk hp rfl (by simp [dr0])) e_dr0 hwf0 (fun _ h => nomatch h) hm0
    fun st1 hm1 hpc1 => ?_
  have hlc : env0.load 0 0 8 = BitVec.ofNat 64 c := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
    exact hc)
  have hlt : env0.load 1 16 8 = BitVec.ofNat 64 job.tasks := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, addr_add]
    exact hjt)
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hsi1 : (reg st1.data .rsi).toNat = c := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm1.regs .rsi _ rfl]
    show (env0.load 0 0 8).toNat = _
    rw [hlc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have hdx1 : (reg st1.data .rdx).toNat = job.tasks := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm1.regs .rdx _ rfl]
    show (env0.load 1 16 8).toNat = _
    rw [hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  have hpc1 := pc_cond (P := job.tasks ≤ c) hpc1 (by
    simp [SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult, hlc, hlt, Nat.mod_eq_of_lt hcl,
      Nat.mod_eq_of_lt htl]
    rw [Bool.eq_iff_iff]
    simp)
  by_cases hge : job.tasks ≤ c
  · rw [ite_eq_left hge, lbl hp (i := 55) rfl] at hpc1
    exact .done _ ⟨hd1, hs1, .inl ⟨hpc1, hsp1, hge⟩⟩
  rw [ite_eq_right hge, nxt (i := 51) rfl] at hpc1
  have hlt' : c < job.tasks := by omega
  -- `dr1`: the environment and the vtable.
  let env1 := Env.ofMachine st1.data [(reg m .rdi + 512#64, 24)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd1]; exact hjob,
    by show (reg m .rdi + 512#64).toNat + 24 ≤ 2 ^ 64; rw [hp512]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1' : Match env1 sDr1 st1.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, hdi1, BitVec.add_assoc],
     by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, hdi1], trivial⟩
  refine exec_at (blk hp rfl (by simp [dr1])) e_dr1 hwf1 (fun _ h => nomatch h) hpc1 hm1'
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 52) rfl] at hpc2
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq hwf1 rfl).trans hd1
  have hs2 : Saved m st2.data := hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm1' hm2 rfl rfl).trans hsp1
  have hsi2 : (reg st2.data .rsi).toNat = c := by
    show (st2.data.regs.get64 .rsi).toNat = _
    rw [Match.reg_eq (r := .rsi) hm1' hm2 rfl rfl]; exact hsi1
  have hdx2 : (reg st2.data .rdx).toNat = job.tasks := by
    show (st2.data.regs.get64 .rdx).toNat = _
    rw [Match.reg_eq (r := .rdx) hm1' hm2 rfl rfl]; exact hdx1
  have hdi2 : reg st2.data .rdi = job.data := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ rfl]
    show env1.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd1]
      exact hjd), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hax2 : reg st2.data .rax = job.vtable := by
    show st2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ rfl]
    show env1.load 0 8 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, addr_add, hd1]
      exact hjv), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- `dr2`: the trampoline.
  let env2 := Env.ofMachine st2.data [(job.vtable + 40#64, 8)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact hje.1,
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2' : Match env2 sDr2 st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by
      simp [Sym.eval, Env.base_ofMachine_eq]
      rw [show st2.data.regs.get64 .rax = job.vtable from hax2]
      bv_omega, trivial⟩
    trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [dr2])) e_dr2 hwf2 (fun _ h => nomatch h) hpc2 hm2'
    fun st3 hm3 hpc3 => ?_
  simp only [PcOk] at hpc3
  rw [nxt (i := 53) rfl] at hpc3
  have hax3 : reg st3.data .rax = job.entry.toBitVec := by
    show st3.data.regs.get64 .rax = _
    rw [hm3.regs .rax _ rfl]
    show env2.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd2]
      exact hje), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq hwf2 rfl).trans hd2
  have hs3 : Saved m st3.data := hs2.trans (Match.saved hm2' hm3 hwf2 rfl (by decide))
  -- `drj` and `drc`: `drain`'s frame.
  refine run0 hp (i := 54) rfl (by simp [drj]) e_drj (fun _ h => nomatch h) hpc3 fun st4 hm4 hpc4 => ?_
  simp only [PcOk] at hpc4
  rw [lbl hp (i := 64) rfl] at hpc4
  refine run0 hp (i := 64) rfl (by simp [drc]) e_drc (fun _ h => nomatch h) hpc4 fun st5 hm5 hpc5 => ?_
  simp only [PcOk] at hpc5
  refine .done _ ⟨(hm5.dmem_eq (Env.wf_nil _) rfl).trans ((hm4.dmem_eq (Env.wf_nil _) rfl).trans hd3),
    hs3.trans ((Match.saved (match_nil _) hm4 (Env.wf_nil _) rfl (by decide)).trans
      (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))), .inr ⟨hpc5, ?_, hlt', ?_, ?_, ?_, ?_⟩⟩
  · show st5.data.regs.get64 .rsp = _
    rw [hm5.regs .rsp _ rfl]
    have : st4.data.regs.get64 .rsp = rspOf m := (Match.reg_eq (r := .rsp) (match_nil _) hm4 rfl rfl).trans
      ((Match.reg_eq hm2' hm3 rfl rfl).trans hsp2)
    simp [Sym.eval, BinOp.apply, this]
  · exact (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans hax3)
  · exact (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans
      ((Match.reg_eq hm2' hm3 rfl rfl).trans hdi2))
  · rw [show reg st5.data .rsi = reg st2.data .rsi from (Match.reg_eq (match_nil _) hm5 rfl rfl).trans
      ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans (Match.reg_eq hm2' hm3 rfl rfl))]
    exact hsi2
  · rw [show reg st5.data .rdx = reg st2.data .rdx from (Match.reg_eq (match_nil _) hm5 rfl rfl).trans
      ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans (Match.reg_eq hm2' hm3 rfl rfl))]
    exact hdx2

omit [Host] in
/-- The return address of `drain`'s call is on `drain`'s scratch stack. -/
theorem slot_scratch {S : Nat} {m : MachineData} {q : BitVec 64}
    (hq : InRange (rspOf m - 16#64) 8 q) : scratch m (S + drainFrame) q := by
  unfold scratch InRange drainFrame at *
  bv_omega

omit [Host] in
/-- The callee's stack below `drain`'s frame is on `drain`'s scratch stack. -/
theorem callee_scratch {S : Nat} {m m0 : MachineData} (hr : rspOf m0 = rspOf m - 16#64) {q : BitVec 64} (hq : scratchRet m0 S q) : scratch m (S + drainFrame) q := by
  unfold scratchRet scratch InRange drainFrame at *
  rw [hr] at hq
  bv_omega

omit [Host] in
/-- `drain`'s return address is off its scratch stack. -/
theorem ret_off_scratch {n : Nat} {m : MachineData} (h1 : n ≤ (rspOf m).toNat)
    (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64} (hq : InRange (rspOf m) 8 q) : ¬ scratch m n q := by
  have e : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratch
  rw [inRange_iff (by rw [e]; omega), e]
  rw [inRange_iff h2] at hq
  omega

/-- **`drain`'s call of the trampoline**, from `drain`'s entry `m` to the trampoline's `m0`. -/
structure Called (k : Nat) (job : Job) (c : Nat) (m m0 : MachineData) : Prop where
  rsp : rspOf m0 = rspOf m - 16#64
  rdi : reg m0 .rdi = job.data
  rsi : (reg m0 .rsi).toNat = c
  rdx : (reg m0 .rdx).toNat = job.tasks
  df : m0.df = false
  saved : ∀ g, calleeSaved g = true → m0.regs.get64 g = m.regs.get64 g
  same : SameOutside m.dmem m0.dmem (InRange (rspOf m - 16#64) 8)
  kept : Kept m.dmem m0.dmem
  ret : retOf m0 = Host.addrOf (k + off 65 + 1)

/-- **`drain` around its one claim**: the claim's run from the trampoline's entry to its return, in a memory that meets `E`
and has `drain`'s return address, or to a state of `Stp`, gives `drain`'s run to its own return, or to `Stp`. -/
theorem drain_call (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat}
    {m : MachineData} (hpre : DrainPre S T job cell c w0 m) (hlt : c < job.tasks) {E : DataMem → Prop}
    {Stp : MachineState → Prop}
    (h : ∀ m0, Called k job c m m0 → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧
      st.data.df = false ∧ E st.data.dmem ∧
      ∀ q, InRange (rspOf m) 8 q → st.data.dmem.get? q = m.dmem.get? q) ∨ Stp st) ⟨m0, job.entry⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ E st.data.dmem ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = false) ∨ Stp st)
      ⟨m, Kraken.label! drainLabel⟩ := by
  have hstk := hpre.1
  have hstk1 := hstk.1
  refine (drain_head hp hdf hpre).bind fun st ⟨hdf1, hd1, hsv1, hst⟩ => ?_
  rcases hst with ⟨-, -, hge⟩ | ⟨hpc, hsp, -, hax, hdi, hsi, hdx⟩
  · omega
  obtain ⟨d, pc⟩ := st
  dsimp only at hdf1 hd1 hsv1 hpc hsp hax hdi hsi hdx
  subst hpc
  have hsp' : rspOf d - 8#64 = rspOf m - 16#64 := by
    rw [show rspOf d = rspOf m - 8#64 from hsp]
    bv_omega
  refine (call_rax (blk hp (i := 65) rfl (by simp [drt])) d (fun i hi => ?_)
    (post := fun st ↦ ∃ m0, st = ⟨m0, job.entry⟩ ∧ Called k job c m m0) fun m0 h1 h2 h3 h4 h5 =>
      ⟨m0, ?_, h1.trans hsp', (h2 .rdi (by decide)).trans hdi, by rw [h2 .rsi (by decide)]; exact hsi,
        by rw [h2 .rdx (by decide)]; exact hdx, h3.trans hdf1, fun g hg => ?_, by rw [← hsp', ← hd1]; exact h4.1,
        by rw [← hd1]; exact h4.2, h5⟩).bind ?_
  · rw [hd1, hsp']
    exact mapped_of_scratchRet hstk (scratch_scratchRet (slot_scratch (inRange_ofNat hi (by decide))))
  · rw [show d.regs.get64 .rax = job.entry.toBitVec from hax, Int64.ofBitVec_toBitVec]
  · exact (h2 g (by rintro rfl; cases hg)).trans (hsv1.1 g hg)
  rintro st ⟨m0, rfl, hc⟩
  refine (h m0 hc).bind fun st he => ?_
  rcases he with ⟨e1, e2, e3, e4, e5, e6⟩ | he
  rotate_left
  · exact .done _ (.inr he)
  have hpc1 : st.pc = Host.addrOf (k + off 66) := by
    rw [e1, hc.ret]
    exact nxt (i := 65) (b := drt) rfl
  refine Eventually.mono (Eventually.dfKept hdf (Q := fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    st'.data.dmem = st.data.dmem ∧ Saved st.data st'.data) ?_) fun st' ⟨⟨g1, g2, g3, g5⟩, g6⟩ =>
      .inl ⟨g1, g2, by rw [g3]; exact e5, fun g hg => (g5.1 g hg).trans ((e3 g hg).trans (hc.saved g hg)), g6.trans e4⟩
  refine run0 hp (i := 66) rfl (by simp [dra]) e_dra (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  have hd2 := hm2.dmem_eq (Env.wf_nil _) rfl
  refine (ret1 hp (i := 67) rfl (by simp [drr]) e_drr rfl rfl rfl (by decide) hpc2 (stackOk_zero hstk) ?_ fun i hi => ?_).mono
    fun st' ⟨g1, g2, g3, _, g5⟩ => ⟨g1, g2, g3.trans hd2,
      (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)).trans g5⟩
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ rfl]
    have : st.data.regs.get64 .rsp = rspOf m - 8#64 := e2.trans (by rw [hc.rsp]; bv_omega)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, this]
    exact (BitVec.add_comm _ _).trans (BitVec.sub_add_cancel _ _)
  · rw [hd2]
    exact e6 _ (inRange_ofNat hi (by decide))

end

end

end ProverAsm.Runtime.LibcWitness
