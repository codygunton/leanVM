module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.LogMiss.Call
public import ProverX64V3Clmul.Hints.LogMiss.Eval
public import ProverX64V3Clmul.Calib.Run

/-!
# `GPow::log_miss`'s entry, its call of `GPow::find`, and its return

- `At`: a state of the run at block offset `o`, RSP and the callee-saved registers it keeps, what
  the run keeps (`Carry`).
- `entry`: `b0` from the entry, at the call of `GPow::find` with the run's invariant.
- `callFind`: the call, by `FindSpec`, to `b1` with `findBelow x bound` in EAX:EDX.
- `exit15`: `b15`: the pops and `ret` to the caller, the callee-saved registers restored.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **A state of the run** at the block offset `o`, after `find`'s call: RSP 8 above the frame's
base, RBX `self`, R12 and R13 as at the entry, the direction flag clear, and what the run keeps. -/
structure At [Host] (k : Nat) (c : Call) (σ : RtState) (h : GPowHdr) (t : GPow)
    (tb : Option GPowHdr) (o : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  rsp : rspOf st.data = c.F + 8#64
  rbx : reg st.data .rbx = c.a
  r12 : reg st.data .r12 = reg c.m0 .r12
  r13 : reg st.data .r13 = reg c.m0 .r13
  df : st.data.df = false
  cr : Carry c σ h t tb st.data

/-- **A state of the run's tail**, after RBX is overwritten (`b12` on): `At` but RBX. -/
structure AtT [Host] (k : Nat) (c : Call) (σ : RtState) (h : GPowHdr) (t : GPow)
    (tb : Option GPowHdr) (o : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  rsp : rspOf st.data = c.F + 8#64
  r12 : reg st.data .r12 = reg c.m0 .r12
  r13 : reg st.data .r13 = reg c.m0 .r13
  df : st.data.df = false
  cr : Carry c σ h t tb st.data

theorem At.tail [Host] {k : Nat} {c : Call} {σ : RtState} {h : GPowHdr} {t : GPow}
    {tb : Option GPowHdr} {o : Nat} {st : MachineState} (ha : At k c σ h t tb o st) :
    AtT k c σ h t tb o st :=
  ⟨ha.pc, ha.rsp, ha.r12, ha.r13, ha.df, ha.cr⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- The frame's environment: region 0 the 56 bytes from the frame's base. -/
abbrev stkEnv (c : Call) (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(c.F, 56)] (fun _ ↦ 0) ret

omit [Host] in
theorem F_add (c : Call) (o : Nat) (ho : o < 56) (hT : 48 ≤ (rspOf c.m0).toNat)
    (htop : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64) :
    (c.F + BitVec.ofNat 64 o).toNat = (rspOf c.m0).toNat - 48 + o := by
  have hF : c.F.toNat = (rspOf c.m0).toNat - 48 := toNat_sub_of_le hT
  rw [toNat_add_of_lt (by rw [hF]; omega), hF]


theorem Ctx.T48 (C : Ctx c) : 48 ≤ (rspOf c.m0).toNat := by
  have := C.T; simp only [Call.N, extendFrame, logMissFrame] at this; omega

theorem stk_wf (C : Ctx c) {m : MachineData} (hk : KeptOff (fun p ↦ c.σ0.own p ∨ InRegions c.old p) c.m0.dmem m.dmem) {ret : BitVec 64} :
    (stkEnv c m ret).WF := by
  have hT := C.T48
  have htop := C.top
  have hF := C.F_toNat
  refine Env.wf_of ⟨⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  · obtain ⟨h1, h2, -, h4⟩ := C.stk (show scratchRet c.m0 c.N (c.F + BitVec.ofNat 64 i) by
      rw [C.stk_iff, F_add c i (by omega) hT htop]
      have := C.T; simp only [Call.N, extendFrame, logMissFrame] at this ⊢; omega)
    exact hk _ (fun h ↦ h.elim h2 h4) h1
  · show c.F.toNat + 56 ≤ 2 ^ 64
    rw [hF]; omega

end

/-! ## The entry -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **`b0`**: from the entry, the pushes, at the call of `GPow::find` with RSP at the frame's base,
`self`, `x` and `bound` in RDI, RSI, RDX, and the run's invariant. -/
theorem entry (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Kraken.label! gpowFindLabel →
      retOf st.data = Host.addrOf (k + b1Offset) → rspOf st.data = c.F →
      reg st.data .rdi = c.a → reg st.data .rsi = reg c.m0 .rsi → reg st.data .rdx = reg c.m0 .rdx →
      reg st.data .rbx = c.a → reg st.data .r12 = reg c.m0 .r12 → reg st.data .r13 = reg c.m0 .r13 →
      st.data.df = false → Carry c c.σ0 c.h0 c.t0 c.tb0 st.data →
      Mapped st.data.dmem c.F 56 → (∀ q, ¬ InRange c.F 48 q → st.data.dmem.get? q = c.m0.dmem.get? q) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨c.m0, Kraken.label! gpowLogMissLabel⟩ := by
  have hT := C.T48
  have hT' := C.T
  have htop := C.top
  have hF := C.F_toNat
  simp only [Call.N, extendFrame, logMissFrame] at hT'
  set ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec with hret0
  set env := Env.ofMachine c.m0 [(c.F, 56), (c.a, gpowBytes)] (fun _ ↦ 0) ret0 with henv
  have hfrS : ∀ i < 56, scratchRet c.m0 c.N (c.F + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [C.stk_iff, F_add c i (by omega) hT htop]
    simp only [Call.N, extendFrame, logMissFrame]; omega
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ (C.stk (hfrS i hi)).1, by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega⟩,
      ⟨C.heap.2.1, C.a_noWrap⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    exact apart_of_notIn (by show 0 < 56; decide) (by show 0 < gpowBytes; decide) (by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega)
      fun i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := inRange_elim hin
        exact (C.stk (he ▸ hfrS j hj)).2.2.1 (inRange_off0 hi)
  have hm0 : Match env entryS c.m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf c.m0 = c.F + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl]
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = reg c.m0 .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hentry : Kraken.label! gpowLogMissLabel = Host.addrOf (k + b0Offset) := by
    rw [show gpowLogMissLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  rw [hentry]
  refine df_then hdk (exec_then (R := fun st ↦ Match env pE.out st.data ∧
      PcOk env pE.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) pE.run hwf (fun _ _ ↦ rfl) hm0
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [pE_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hrbx1, hrdi1, hrsp1, hk1⟩ := pE_regs
  have hb0 : env.regions[0]? = some (c.F, 56) := rfl
  have hk01 : Kept c.m0.dmem st1.data.dmem := hm1.kept hwf
  have hs01 : SameOutside c.m0.dmem st1.data.dmem (InRange c.F 48) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [pE_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1, hb0] at hbs
    cases hbs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega)]
    omega
  have hpush : ∀ o (v : Reg64), o + 8 ≤ 56 →
      (∀ i < 8, findWrite 0 (o + i) pE.out.mem = some (.reg v, i)) →
      WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 (reg c.m0 v).toNat :=
    fun o v ho hw ↦ wordAt_of_byteOf (hm1.bytesAt_write hb0 ho hw)
  have hpu : Pushed c st1.data.dmem :=
    ⟨hpush 16 .rbx (by decide) (by rw [pE_mem]; decide),
      hpush 24 .r14 (by decide) (by rw [pE_mem]; decide),
      hpush 32 .r15 (by decide) (by rw [pE_mem]; decide),
      hpush 40 .rbp (by decide) (by rw [pE_mem]; decide),
      fun j hj ↦ hs01 _ fun hin ↦ by
        have htopE : c.E.toNat + 8 ≤ 2 ^ 64 := htop
        have hTE : 48 ≤ c.E.toNat := hT
        have hFE : c.F.toNat = c.E.toNat - 48 := hF
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hFE]; omega), hFE,
          toNat_add_of_lt (by omega)] at hin
        omega⟩
  have r1 : ∀ r ∈ regs16.removeAll [.rbx, .rdi, .rsp], reg st1.data r = reg c.m0 r :=
    fun r hr ↦ hm1.regs r _ (hk1 r hr)
  have e_a : (Sym.ptr 1 0).eval env = c.a := by
    show c.a + BitVec.ofInt 64 0 = c.a
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine cont st1 (by rw [hpc1]; rfl) (by rw [hret1, Nat.add_assoc, b0_next]) ?_
    ((hm1.regs _ _ hrdi1).trans e_a) (r1 .rsi (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)) (r1 .rdx (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩))
    ((hm1.regs _ _ hrbx1).trans e_a) (r1 .r12 (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)) (r1 .r13 (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩))
    (hdf1.trans C.df0) (Carry.init C hk01 hs01 hpu) (fun i hi ↦ hk01 _ (C.stk (hfrS i hi)).1)
    fun q hq ↦ hs01 q hq
  show st1.data.regs.get64 .rsp = _
  rw [hm1.regs _ _ hrsp1]
  show c.F + BitVec.ofInt 64 0 = c.F
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The callees' stack, as numbers. -/
theorem callee_stk (C : Ctx c) {m : MachineData} (hr : rspOf m = c.F) :
    c.n ≤ (rspOf m).toNat ∧ (rspOf m - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.N ∧
      (rspOf m).toNat = (rspOf c.m0).toNat - 48 := by
  have hT := C.T
  have hF := C.F_toNat
  simp only [Call.N, extendFrame, logMissFrame] at hT
  refine ⟨by rw [hr, hF]; simp only [Call.n, extendFrame]; omega, ?_, by rw [hr, hF]⟩
  rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hF]; simp only [Call.n, extendFrame]; omega), hr, hF]
  simp only [Call.n, Call.N, extendFrame, logMissFrame]
  omega

/-- A region apart from the entry's stack is apart from a callee's. -/
theorem apart_callee (C : Ctx c) {m : MachineData} (hr : rspOf m = c.F) {x : BitVec 64} {l : Nat}
    (h : Apart x l (rspOf c.m0 - BitVec.ofNat 64 c.N) (c.N + 8)) :
    Apart x l (rspOf m - BitVec.ofNat 64 c.n) (c.n + 8) := by
  obtain ⟨-, h1, -⟩ := callee_stk C hr
  have h0 : (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat = (rspOf c.m0).toNat - c.N :=
    KeccakGkr.toNat_sub_of_le C.T
  unfold Apart at h ⊢
  rw [h0] at h
  rw [h1]
  simp only [Call.n, Call.N, extendFrame, logMissFrame] at h ⊢
  omega

omit [Host] in
theorem n_find : c.S + 32 + findFrame = c.n := by simp only [Call.n, findFrame, extendFrame]

/-- **The call of `GPow::find`**, to `b1` with `findBelow x bound` in EAX:EDX. -/
theorem callFind (C : Ctx c) (hfind : FindSpec c.rt (c.S + 32))
    {R : MachineState → Prop} (hstop : ∀ st, AllocAbort st → R st) {st : MachineState}
    (hpc : st.pc = Kraken.label! gpowFindLabel) (hret : retOf st.data = Host.addrOf (k + b1Offset))
    (hrsp : rspOf st.data = c.F) (hrdi : reg st.data .rdi = c.a)
    (hrsi : reg st.data .rsi = reg c.m0 .rsi) (hrdx : reg st.data .rdx = reg c.m0 .rdx)
    (hrbx : reg st.data .rbx = c.a) (hr12 : reg st.data .r12 = reg c.m0 .r12)
    (hr13 : reg st.data .r13 = reg c.m0 .r13) (hdf : st.data.df = false)
    (cr : Carry c c.σ0 c.h0 c.t0 c.tb0 st.data)
    (hag : ∀ q, ¬ InRange c.F 48 q → st.data.dmem.get? q = c.m0.dmem.get? q)
    (cont : ∀ st' σ' tb', At k c σ' c.h0 c.t0 tb' b1Offset st' →
      OptU32 st'.data (c.t0.findBelow c.x c.bound) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hn1, hn2, hn3⟩ := callee_stk C hrsp
  have hT := C.T
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  -- The vtable's word: off the entry's stack, so as at the entry.
  have hvt : VtableAt st.data.dmem := by
    obtain ⟨hw, hnw⟩ := C.vt
    refine ⟨hw.of_agree fun i hi ↦ hag _ fun hin ↦ ?_, hnw⟩
    obtain ⟨hcnw, hcap, -⟩ := C.voff
    have hin' : scratchRet c.m0 c.N (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := by
      obtain ⟨j, hj, he⟩ := inRange_elim hin
      rw [he, C.stk_iff, F_add c j (by omega) C.T48 htop]
      simp only [Call.N, extendFrame, logMissFrame]; omega
    exact not_in_of_apart hcap hcnw C.stk_noWrap hin' (inRange_off0 hi)
  have hpre : GPowPre c.rt (c.S + 32 + findFrame) c.σ0 c.h0 c.t0 st.data ∧
      (reg st.data .rdx).toNat ≤ maxIndex ∧ DlogTableAt c.σ0 st.data.dmem c.tb0 ∧
      TableOffStack st.data (c.S + 32 + findFrame) ∧ VtableAt st.data.dmem ∧
      VtableOffStack c.σ0 st.data (c.S + 32 + findFrame) ∧ ConstsOffTable ∧
      OffTable c.tb0 ((reg st.data .rdi, gpowBytes) :: c.h0.blocks c.t0) ∧
      TableBlocksOffStack c.tb0 st.data (c.S + 32 + findFrame) := by
    rw [n_find]
    have h1 : (rspOf c.m0).toNat - c.N ≤ (rspOf st.data).toNat - c.n := by
      rw [hn3]; simp only [Call.n, Call.N, extendFrame, logMissFrame]; omega
    have h2 : (rspOf st.data).toNat ≤ (rspOf c.m0).toNat := by rw [hn3]; omega
    exact ⟨cr.gpowPre C hrsp hdf hrdi, by rw [hrdx]; exact C.bnd, cr.tab, apart_callee C hrsp C.toff,
      hvt, ConstArea.of_stack C.voff C.T hn1 h1 h2, C.ct, by rw [hrdi]; exact cr.offt,
      fun g hg b hb ↦ apart_callee C hrsp (cr.tbstk g hg b hb)⟩
  refine Init.eventually_at hpc (Eventually.bind (hfind c.σ0 c.h0 c.t0 c.tb0 st.data hpre)
    fun st' h' ↦ ?_)
  rcases h' with ⟨hpc', hrsp', σ', tb', hpost, htab', hstep, hofft', hopt, -⟩ | hst
  swap
  · exact .done _ (hstop _ hst)
  rw [n_find, hrdi] at hpost
  rw [hrdi] at hofft'
  obtain ⟨hdf', hrp, hown, hgp, hswap, -, hhand, -, -, hhk⟩ := hpost
  have hsv := hrp.1
  refine cont st' σ' tb' ⟨by rw [hpc', hret], by rw [hrsp', hrsp], ?_, ?_, ?_, hdf',
    cr.callFind C hrsp hrp hown hgp (by simpa using hswap) hhand htab' hstep hofft' hhk⟩ ?_
  · exact (hsv.1 .rbx rfl).trans hrbx
  · exact (hsv.1 .r12 rfl).trans hr12
  · exact (hsv.1 .r13 rfl).trans hr13
  · rwa [hrsi, hrdx] at hopt

/-! ## The return -/

/-- **`b15`**: the pops and `ret` to the caller, the callee-saved registers restored. -/
theorem exit15 (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop} {st : MachineState}
    (hst : AtT k c σ h t tb b15Offset st)
    (cont : ∀ st', st'.pc = retOf c.m0 → rspOf st'.data = rspOf c.m0 + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = c.m0.regs.get64 r) →
      st'.data.dmem = st.data.dmem → st'.data.df = false →
      reg st'.data .rax = reg st.data .rax → reg st'.data .rdx = reg st.data .rdx →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf : (stkEnv c st.data 0).WF := stk_wf C hst.cr.kept
  have hm : Match (stkEnv c st.data 0) stkS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = c.F + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl]
    exact hst.rsp
  refine FindProof.run_block hdk (b15_in_code.trans hp.1 (List.cons_ne_nil _ _)) p15.run hwf
    (fun _ h ↦ by rw [p15_exit] at h; cases h) hst.pc hm fun st' hm' hpc' hdf' ↦ ?_
  rw [p15_exit] at hpc'
  simp only [PcOk] at hpc'
  obtain ⟨hrsp', hrbx, hr14, hr15, hrbp, hk⟩ := p15_regs
  have hpu := hst.cr.pu
  have hpop : ∀ r o, p15.out.reg r = some (.load 0 o 8) →
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat →
      st'.data.regs.get64 r = c.m0.regs.get64 r := fun r o hr hw ↦ by
    rw [hm'.regs _ _ hr]
    show (stkEnv c st.data 0).load 0 o 8 = _
    rw [load_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk' : ∀ r ∈ [Reg64.rax, .rdx, .r12, .r13], reg st'.data r = reg st.data r :=
    fun r hr ↦ hm'.regs _ _ (hk r hr)
  refine cont st' ?_ ?_ ?_ (hm'.dmem_eq hwf p15_mem) (hdf'.trans hst.df)
    (hk' .rax (by simp)) (hk' .rdx (by simp))
  · rw [hpc']
    exact load_ret (F := 48) (rest := []) (StackOk.mono C.rtpre.1 (by
      simp only [Call.N, extendFrame, logMissFrame]; omega)) hpu.ret
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs _ _ hrsp']
    show c.F + BitVec.ofInt 64 56 = rspOf c.m0 + 8#64
    rw [show BitVec.ofInt 64 56 = 56#64 from rfl]
    bv_omega
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hpop _ _ hrbx hpu.rbx
    · exact hpop _ _ hrbp hpu.rbp
    · exact (hk' .r12 (by simp)).trans hst.r12
    · exact (hk' .r13 (by simp)).trans hst.r13
    · exact hpop _ _ hr14 hpu.r14
    · exact hpop _ _ hr15 hpu.r15

/-! ## `find`'s flag -/

/-- **`b1`**: `find`'s flag in EAX; `None` through `b11` to `b15` with EAX `0`, else on to `b2`. -/
theorem flag (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop} {st : MachineState}
    {r : Option Nat} (hst : At k c σ h t tb b1Offset st) (hopt : OptU32 st.data r)
    (hnone : ∀ st', At k c σ h t tb b15Offset st' → r = none → (reg st'.data .rax).setWidth 32 = 0 →
      Eventually (step1 Host.exe) R st')
    (hsome : ∀ v, r = some v → ∀ st', At k c σ h t tb b2Offset st' →
      (reg st'.data .rdx).setWidth 32 = BitVec.ofNat 32 v → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial .nil
  refine FindProof.run_block hdk (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) p1.run hwf
    (fun _ h ↦ by rw [p1_exit] at h; cases h) hst.pc
    (match_ofMachine trivial trivial trivial trivial trivial) fun st1 hm1 hpc1 hdf1 ↦ ?_
  have hk1 : ∀ r ∈ regs16, reg st1.data r = reg st.data r := fun r hr ↦ hm1.regs _ _ (p1_regs r hr)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf p1_mem
  have hat : ∀ o, st1.pc = Host.addrOf (k + o) → At k c σ h t tb o st1 := fun o hpc ↦
    ⟨hpc, (hk1 .rsp (by simp [regs16])).trans hst.rsp, (hk1 .rbx (by simp [regs16])).trans hst.rbx,
      (hk1 .r12 (by simp [regs16])).trans hst.r12, (hk1 .r13 (by simp [regs16])).trans hst.r13,
      hdf1.trans hst.df, hst.cr.frameWrite C (fun _ h ↦ by rw [hd1]; exact h)
        (W := fun _ ↦ False) (fun q _ ↦ by rw [hd1]) (fun _ h ↦ h.elim) (hd1 ▸ hst.cr.pu)⟩
  rw [p1_exit] at hpc1
  have hc : (SBool.not (.cmp .eq .W32 (.reg .rax) (.lit 1))).eval (Env.ofMachine st.data []) =
      r.isNone := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rax = reg st.data .rax from rfl, hopt.1]
    cases r <;> rfl
  simp only [PcOk, hc] at hpc1
  cases hr : r with
  | none =>
    simp only [hr, Option.isNone_none, ↓reduceIte] at hpc1
    rw [hp.label label_1_at, label_1_eq] at hpc1
    -- `b11`: EAX `0`, on to `b15`.
    have hwf' : (Env.ofMachine st1.data []).WF := Env.wf_of trivial .nil
    refine FindProof.run_block hdk (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) p11.run hwf'
      (fun _ h ↦ by rw [p11_exit] at h; cases h) hpc1
      (match_ofMachine trivial trivial trivial trivial trivial) fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [p11_exit] at hpc2
    obtain ⟨hrax2, hk2⟩ := p11_regs
    have hk2' : ∀ r ∈ regs16.removeAll [.rax], reg st2.data r = reg st1.data r :=
      fun r hr ↦ hm2.regs _ _ (hk2 r hr)
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf' p11_mem
    have hat1 := hat b11Offset hpc1
    refine hnone st2 ⟨by rw [hpc2, hp.label label_2_at, label_2_eq],
      (hk2' .rsp (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)).trans hat1.rsp,
      (hk2' .rbx (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)).trans hat1.rbx,
      (hk2' .r12 (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)).trans hat1.r12,
      (hk2' .r13 (List.mem_filter.mpr ⟨by simp [regs16], rfl⟩)).trans hat1.r13,
      hdf2.trans hat1.df, hat1.cr.frameWrite C (fun _ h ↦ by rw [hd2]; exact h)
        (W := fun _ ↦ False) (fun q _ ↦ by rw [hd2]) (fun _ h ↦ h.elim) (hd2 ▸ hat1.cr.pu)⟩ hr ?_
    show (st2.data.regs.get64 .rax).setWidth 32 = 0
    rw [hm2.regs _ _ hrax2]
    rfl
  | some v =>
    simp only [hr, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine hsome v hr st1 (hat b2Offset (by rw [hpc1, Nat.add_assoc, b1_next])) ?_
    rw [hk1 .rdx (by simp [regs16])]
    exact hopt.2 v hr

end

end ProverX64V3Clmul.Hints.LogMissProof
