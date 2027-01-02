import ProverX64V3Clmul.Runtime.Threads.Lift
import ProverX64V3Clmul.Runtime.Threads.LibApart
import ProverAsm.Runtime.Bytes
import ProverX64V3Clmul.Runtime.Common
import Elf.X64.Sym.WalkIn

/-!
# A call of `memcpy`, `memmove`, `memset` or `bcmp` is a step within a rely (threads, a site)

The sequential proofs take such a call as one step (`MemCallIn`: the contract, its region within `Rd` and `Wr`).
The thread model takes it as one step of the C library's `Call` on the thread's view, which `MemCalls` makes the
same contract with its region `memRd`/`memWr` (the stack at the runtime's budget).

- `memIn`: a call by `MemCallIn` has its region `memRd`/`memWr` within `Rd`/`Wr`, so the budget's stack is inside
  the caller's own, and is the same call with that region;
- `memRet`: such a call returns, to a state built here (`retWith`); `memCallIn_frame`: it changes only its `Wr`;
- `stepAt_mem`: such a call is a step within any rely `R` that gives agreement on `Rd` and `Wr` and survives equal
  writes in `Wr`, from any state of the library that owns no byte of `Wr`, as `Lift.stepAt_of_acc` is for an
  instruction.

`LibApart`: the entries of the C library that the model must tell apart are apart: `memcpy` and `memmove` (one class:
glibc resolves both to one function), `bcmp`, `memset`, `__tls_get_addr` and `syscall`. The label table does not give
it (it gives each name an address, two names may share one), so it is a premise: OPEN, for P.02's certificate to
close from the checked layout, which has the library's addresses (`LibAddrs`). At a shared address of `memcpy` and
`memmove`, `MemCallIn`'s `memcpy` case implies its `memmove` case (the same post and footprint, a stronger pre), so the
call is `memmove`'s contract.
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt StepA AtomAt EndIn Keeps)

section
variable [Host]

theorem _root_.ProverAsm.Threads.LibApart.ne (h : LibApart) :
    Kraken.label! "memcpy" ≠ Kraken.label! "memset" ∧
    Kraken.label! "memcpy" ≠ Kraken.label! "bcmp" ∧ Kraken.label! "memmove" ≠ Kraken.label! "memset" ∧
    Kraken.label! "memmove" ≠ Kraken.label! "bcmp" ∧ Kraken.label! "memset" ≠ Kraken.label! "bcmp" ∧
    (∀ pc, MemPc pc → pc ≠ Kraken.label! "syscall") ∧ (∀ pc, MemPc pc → pc ≠ Kraken.label! "__tls_get_addr") := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at h1 h2
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := h1
  obtain ⟨m1, m2, m3, m4⟩ := h2
  refine ⟨a2, a1, m2, m1, fun e ↦ b1 e.symm, ?_, ?_⟩ <;>
    rintro pc (rfl | rfl | rfl | rfl) <;> first | assumption | exact fun e ↦ by simp_all

/-! ## The stack below a budget -/

omit [Host] in
theorem stackOk_scr {m : MachineData} {S S' : Nat} (h : StackOk m S) (hle : S' ≤ S) :
    (∀ q, scratch m S' q → scratch m S q) ∧ (∀ q, scratchRet m S' q → scratchRet m S q) := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;> simp only [scratch, scratchRet, InRange] at * <;> bv_omega

omit [Host] in
theorem upTo_mono {Q : MachineData → MachineData → Prop} {m m' : MachineData} {S S' : Nat} (h : StackOk m S)
    (hle : S' ≤ S) (hu : UpToScratch S' Q m m') : UpToScratch S Q m m' :=
  let ⟨d, h1, h2⟩ := hu.1
  ⟨⟨d, h1, fun p hp ↦ h2 p fun h' ↦ hp ((stackOk_scr h hle).1 p h')⟩, hu.2⟩

/-- **A call's region is its contract's at the budget**: `MemCallIn` within `Rd` and `Wr` has `memRd` within `Rd`
and `memWr` within `Wr`, and is the same call with them. -/
theorem memIn (hA : LibApart) {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {P : MachineState → Prop} (h : MemCallIn rt Rd Wr st P) :
    MemPc st.pc ∧ (∀ q, memRd rt st q → Rd q) ∧ (∀ q, memWr rt st q → Wr q) ∧
      MemCallIn rt (memRd rt st) (memWr rt st) st P := by
  obtain ⟨n13, n14, n23, n24, n34, -, -⟩ := hA.ne
  rcases h with ⟨S, hb, hpc, hpre, hst, hdat, hrd, hwr, hpost⟩ | ⟨S, hb, hpc, hpre, hdf, hrd, hwr, hpost⟩ |
    ⟨S, hb, hpc, hpre, hst, hdat, hrd, hwr, hpost⟩ | ⟨S, hb, hpc, hpre, hdf, hrd, hwr, hpost⟩
  · have hsc := stackOk_scr hst hb
    refine ⟨.inl hpc, ?_, ?_, .inl ⟨rt.budget, Nat.le_refl _, hpc, hpre,
      ProverX64V3Clmul.Runtime.StackOk.mono hst hb, hdat.mono fun q hq ↦ hq.imp_right (hsc.2 q), fun q hq ↦ hq.elim (fun h ↦ .inr (.inl ⟨.inl hpc, h⟩)) .inl,
      fun q hq ↦ hq.elim (fun h ↦ .inr ⟨.inl hpc, h⟩) .inl,
      fun st' hr ↦ hpost st' ⟨hr.1, hr.2.1, upTo_mono hst hb hr.2.2.1, hr.2.2.2⟩⟩⟩
    · rintro q (hq | ⟨-, hq⟩ | ⟨hc, -⟩)
      · exact hrd q (.inr (hsc.2 q hq))
      · exact hrd q (.inl hq)
      · exact absurd (hpc.symm.trans hc) n14
    · rintro q (hq | ⟨-, hq⟩)
      · exact hwr q (.inr (hsc.1 q hq))
      · exact hwr q (.inl hq)
  · have hst := hpre.1
    have hsc := stackOk_scr hst hb
    refine ⟨.inr (.inl hpc), ?_, ?_, .inr (.inl ⟨rt.budget, Nat.le_refl _, hpc,
      ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hb, hpre.2⟩, hdf.mono fun q hq ↦ hq.imp_right (hsc.2 q),
      fun q hq ↦ hq.elim (fun h ↦ .inr (.inl ⟨.inr (.inl hpc), h⟩)) .inl,
      fun q hq ↦ hq.elim (fun h ↦ .inr ⟨.inr (.inl hpc), h⟩) .inl,
      fun st' hr ↦ hpost st' ⟨hr.1, hr.2.1, upTo_mono hst hb hr.2.2.1, hr.2.2.2⟩⟩)⟩
    · rintro q (hq | ⟨-, hq⟩ | ⟨hc, -⟩)
      · exact hrd q (.inr (hsc.2 q hq))
      · exact hrd q (.inl hq)
      · exact absurd (hpc.symm.trans hc) n24
    · rintro q (hq | ⟨-, hq⟩)
      · exact hwr q (.inr (hsc.1 q hq))
      · exact hwr q (.inl hq)
  · have hsc := stackOk_scr hst hb
    refine ⟨.inr (.inr (.inl hpc)), ?_, ?_, .inr (.inr (.inl ⟨rt.budget, Nat.le_refl _, hpc, hpre,
      ProverX64V3Clmul.Runtime.StackOk.mono hst hb, hdat.mono fun q hq ↦ hq.imp_right (hsc.2 q), fun q hq ↦ .inl hq,
      fun q hq ↦ hq.elim (fun h ↦ .inr ⟨.inr (.inr hpc), h⟩) .inl,
      fun st' hr ↦ hpost st' ⟨hr.1, hr.2.1, upTo_mono hst hb hr.2.2.1, hr.2.2.2⟩⟩))⟩
    · rintro q (hq | ⟨hc, -⟩ | ⟨hc, -⟩)
      · exact hrd q (hsc.2 q hq)
      · rcases hc with hc | hc | hc
        · exact absurd (hc.symm.trans hpc) n13
        · exact absurd (hc.symm.trans hpc) n23
        · exact absurd (hpc.symm.trans hc) n34
      · exact absurd (hpc.symm.trans hc) n34
    · rintro q (hq | ⟨-, hq⟩)
      · exact hwr q (.inr (hsc.1 q hq))
      · exact hwr q (.inl hq)
  · have hst := hpre.1
    have hsc := stackOk_scr hst hb
    refine ⟨.inr (.inr (.inr hpc)), ?_, ?_, .inr (.inr (.inr ⟨rt.budget, Nat.le_refl _, hpc,
      ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hb, hpre.2⟩, hdf,
      fun q hq ↦ hq.elim (fun h ↦ .inr (.inr ⟨hpc, h⟩)) fun hq ↦ hq.elim
        (fun h ↦ .inr (.inl ⟨.inr (.inr hpc), h⟩)) .inl,
      fun q hq ↦ .inl hq,
      fun st' hr ↦ hpost st' ⟨hr.1, hr.2.1, ⟨hr.2.2.1.1, fun p hp ↦ hr.2.2.1.2.1 p fun h' ↦ hp (hsc.1 p h'),
        hr.2.2.1.2.2⟩, hr.2.2.2⟩⟩))⟩
    · rintro q (hq | ⟨-, hq⟩ | ⟨-, hq⟩)
      · exact hrd q (.inr (.inr (hsc.2 q hq)))
      · exact hrd q (.inr (.inl hq))
      · exact hrd q (.inl hq)
    · rintro q (hq | ⟨hc, -⟩)
      · exact hwr q (hsc.1 q hq)
      · rcases hc with hc | hc | hc
        · exact absurd (hc.symm.trans hpc) n14
        · exact absurd (hc.symm.trans hpc) n24
        · exact absurd (hc.symm.trans hpc) n34

/-- A call reaches any weaker post. -/
theorem memCallIn_mono {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P Q : MachineState → Prop}
    (hPQ : ∀ s, P s → Q s) (h : MemCallIn rt Rd Wr st P) : MemCallIn rt Rd Wr st Q := by
  rcases h with ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩ |
    ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩
  · exact .inl ⟨S, h0, h1, h2, h3, h4, h5, h6, fun s hs ↦ hPQ s (h7 s hs)⟩
  · exact .inr (.inl ⟨S, h0, h1, h2, h4, h5, h6, fun s hs ↦ hPQ s (h7 s hs)⟩)
  · exact .inr (.inr (.inl ⟨S, h0, h1, h2, h3, h4, h5, h6, fun s hs ↦ hPQ s (h7 s hs)⟩))
  · exact .inr (.inr (.inr ⟨S, h0, h1, h2, h4, h5, h6, fun s hs ↦ hPQ s (h7 s hs)⟩))

/-- **A call changes only its `Wr`.** -/
theorem memCallIn_frame {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P : MachineState → Prop}
    (h : MemCallIn rt Rd Wr st P) :
    MemCallIn rt Rd Wr st fun st' ↦ P st' ∧ SameOutside st.data.dmem st'.data.dmem Wr := by
  rcases h with ⟨S, h0, h1, h2, h3, h4, h5, hw, h7⟩ | ⟨S, h0, h1, h2, h4, h5, hw, h7⟩ |
    ⟨S, h0, h1, h2, h3, h4, h5, hw, h7⟩ | ⟨S, h0, h1, h2, h4, h5, hw, h7⟩
  · refine .inl ⟨S, h0, h1, h2, h3, h4, h5, hw, fun st' hr ↦ ⟨h7 st' hr, fun q hq ↦ ?_⟩⟩
    obtain ⟨-, -, ⟨⟨dd, hP, hso⟩, -⟩, -⟩ := hr
    exact (hso q fun h ↦ hq (hw q (.inr h))).trans (hP.2.2.1 q fun h ↦ hq (hw q (.inl h)))
  · refine .inr (.inl ⟨S, h0, h1, h2, h4, h5, hw, fun st' hr ↦ ⟨h7 st' hr, fun q hq ↦ ?_⟩⟩)
    obtain ⟨-, -, ⟨⟨dd, hP, hso⟩, -⟩, -⟩ := hr
    exact (hso q fun h ↦ hq (hw q (.inr h))).trans (hP.2.2.1 q fun h ↦ hq (hw q (.inl h)))
  · refine .inr (.inr (.inl ⟨S, h0, h1, h2, h3, h4, h5, hw, fun st' hr ↦ ⟨h7 st' hr, fun q hq ↦ ?_⟩⟩))
    obtain ⟨-, -, ⟨⟨dd, hP, hso⟩, -⟩, -⟩ := hr
    exact (hso q fun h ↦ hq (hw q (.inr h))).trans (hP.2.2.1 q fun h ↦ hq (hw q (.inl h)))
  · refine .inr (.inr (.inr ⟨S, h0, h1, h2, h4, h5, hw, fun st' hr ↦ ⟨h7 st' hr, fun q hq ↦ ?_⟩⟩))
    exact hr.2.2.1.2.1 q fun h ↦ hq (hw q h)

/-! ## Returns -/

/-- A return from `m`: RAX `rax`, RSP 8 above, memory `dm`, at the return address. -/
def retWith (m : MachineData) (rax : BitVec 64) (dm : DataMem) : MachineState :=
  ⟨{ m with regs := (m.regs.set64 .rax rax).set64 .rsp (rspOf m + 8#64), dmem := dm }, retOf m⟩

omit [Host] in
theorem retWith_rsp (m : MachineData) (rax : BitVec 64) (dm : DataMem) :
    rspOf (retWith m rax dm).data = rspOf m + 8#64 :=
  get64_set64_self (m.regs.set64 .rax rax) .rsp _

omit [Host] in
/-- A return keeps the caller's FS base. -/
theorem retWith_fs (m : MachineData) (rax : BitVec 64) (dm : DataMem) : (retWith m rax dm).data.fsBase = m.fsBase :=
  rfl

omit [Host] in
theorem retWith_rax (m : MachineData) (rax : BitVec 64) (dm : DataMem) : reg (retWith m rax dm).data .rax = rax :=
  (get64_set64_ne (m.regs.set64 .rax rax) (r := .rsp) (r' := .rax) _ (by decide)).trans (get64_set64_self _ _ _)

omit [Host] in
theorem retWith_saved (m : MachineData) (rax : BitVec 64) {dm : DataMem} (hk : Kept m.dmem dm) :
    Saved m (retWith m rax dm).data :=
  ⟨fun r hr ↦ by cases r <;> first | rfl | (simp [calleeSaved] at hr), hk⟩

/-- `memcpy`'s and `memmove`'s memory after the call. -/
def copied (m : MachineData) : DataMem :=
  writeBytes m.dmem (reg m .rdi) (fun i ↦ (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).getD 0) (reg m .rdx).toNat

omit [Host] in
theorem copied_post {m : MachineData} (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat) :
    MemcpyPost m (retWith m (reg m .rdi) (copied m)).data := by
  have hn : (reg m .rdx).toNat ≤ 2 ^ 64 := by have := hnw; unfold NoWrap at this; omega
  refine ⟨retWith_rax _ _ _, fun i hi ↦ ?_, fun p hp ↦ ?_, retWith_saved _ _ (kept_writeBytes _ _ _ _)⟩
  · have hi' : i < (reg m .rdx).toNat := by simpa [NativeRustcX64.bytesOf] using hi
    show (copied m).get? _ = _
    rw [copied, get?_writeBytes _ _ _ _ _ hn, toNat_add_ofNat_sub _ (by omega), ite_eq_left hi']
    simp [NativeRustcX64.bytesOf, Std.ExtHashMap.get?_eq_getElem?]
  · have hp' : ¬ (p - reg m .rdi).toNat < (reg m .rdx).toNat := hp
    show (copied m).get? _ = _
    rw [copied, get?_writeBytes _ _ _ _ _ hn, ite_eq_right hp']

/-- `memset`'s memory after the call. -/
def filled (m : MachineData) : DataMem :=
  writeBytes m.dmem (reg m .rdi) (fun _ ↦ UInt8.ofNat (reg m .rsi).toNat) (reg m .rdx).toNat

omit [Host] in
theorem filled_post {m : MachineData} (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat) :
    MemsetPost m (retWith m (reg m .rdi) (filled m)).data := by
  have hn : (reg m .rdx).toNat ≤ 2 ^ 64 := by have := hnw; unfold NoWrap at this; omega
  refine ⟨retWith_rax _ _ _, fun i hi ↦ ?_, fun p hp ↦ ?_, retWith_saved _ _ (kept_writeBytes _ _ _ _)⟩
  · have hi' : i < (reg m .rdx).toNat := by simpa using hi
    show (filled m).get? _ = _
    rw [filled, get?_writeBytes _ _ _ _ _ hn, toNat_add_ofNat_sub _ (by omega), ite_eq_left hi']
    simp
  · have hp' : ¬ (p - reg m .rdi).toNat < (reg m .rdx).toNat := hp
    show (filled m).get? _ = _
    rw [filled, get?_writeBytes _ _ _ _ _ hn, ite_eq_right hp']

open Classical in
/-- `bcmp`'s result: `0` on equal strings. -/
noncomputable def cmpRax (m : MachineData) : BitVec 64 :=
  if bytesOf m.dmem (reg m .rdi) (reg m .rdx).toNat = bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat then 0#64
  else 1#64

omit [Host] in
theorem cmp_post (S : Nat) (m : MachineData) : BcmpPost S m (retWith m (cmpRax m) m.dmem).data := by
  refine ⟨?_, fun _ _ ↦ rfl, retWith_saved _ _ fun _ h ↦ h⟩
  rw [retWith_rax, cmpRax]
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [h, iff_false]
    exact fun e ↦ by have := congrArg BitVec.toNat e; simp at this

omit [Host] in
theorem upTo_self {Q : MachineData → MachineData → Prop} {m m' : MachineData} (S : Nat) (hQ : Q m m')
    (hk : Kept m.dmem m'.dmem) : UpToScratch S Q m m' :=
  ⟨⟨m'.dmem, hQ, fun _ _ ↦ rfl⟩, hk⟩

/-- **A call returns**: to `retWith`'s state, with the caller's FS base, which every post of the call meets. -/
theorem memRet (hA : LibApart) {rt : Runtime} {st : MachineState} {Q₀ : MachineState → Prop}
    (h : MemCallIn rt (memRd rt st) (memWr rt st) st Q₀) :
    ∃ st', st'.data.fsBase = st.data.fsBase ∧ ∀ Q, MemCallIn rt (memRd rt st) (memWr rt st) st Q → Q st' := by
  obtain ⟨n13, n14, n23, n24, n34, -, -⟩ := hA.ne
  rcases h with ⟨S, -, hpc, hpre, -, hdf, -⟩ | ⟨S, -, hpc, hpre, hdf, -⟩ |
    ⟨S, -, hpc, hpre, -, hdf, -⟩ | ⟨S, -, hpc, hpre, hdf, -⟩
  · refine ⟨retWith st.data (reg st.data .rdi) (copied st.data), rfl, fun Q hQ ↦ ?_⟩
    rcases hQ with ⟨S', -, -, -, -, -, -, -, hp⟩ | ⟨S', -, -, -, -, -, -, hp⟩ | ⟨_, -, h', -⟩ | ⟨_, -, h', -⟩
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, upTo_self S' (copied_post hpre.2.2.2.1) (kept_writeBytes _ _ _ _), hdf.call.df⟩
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, upTo_self S' (copied_post hpre.2.2.2.1) (kept_writeBytes _ _ _ _), hdf.call.df⟩
    · exact absurd (hpc.symm.trans h') n13
    · exact absurd (hpc.symm.trans h') n14
  · refine ⟨retWith st.data (reg st.data .rdi) (copied st.data), rfl, fun Q hQ ↦ ?_⟩
    rcases hQ with ⟨S', -, -, -, -, -, -, -, hp⟩ | ⟨S', -, -, -, -, -, -, hp⟩ | ⟨_, -, h', -⟩ | ⟨_, -, h', -⟩
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, upTo_self S' (copied_post hpre.2.2.2.1) (kept_writeBytes _ _ _ _), hdf.call.df⟩
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, upTo_self S' (copied_post hpre.2.2.2.1) (kept_writeBytes _ _ _ _), hdf.call.df⟩
    · exact absurd (hpc.symm.trans h') n23
    · exact absurd (hpc.symm.trans h') n24
  · refine ⟨retWith st.data (reg st.data .rdi) (filled st.data), rfl, fun Q hQ ↦ ?_⟩
    rcases hQ with ⟨_, -, h', -⟩ | ⟨_, -, h', -⟩ | ⟨S', -, -, -, -, -, -, -, hp⟩ | ⟨_, -, h', -⟩
    · exact absurd (h'.symm.trans hpc) n13
    · exact absurd (h'.symm.trans hpc) n23
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, upTo_self S' (filled_post hpre.2.2.1) (kept_writeBytes _ _ _ _), hdf.call.df⟩
    · exact absurd (hpc.symm.trans h') n34
  · refine ⟨retWith st.data (cmpRax st.data) st.data.dmem, rfl, fun Q hQ ↦ ?_⟩
    rcases hQ with ⟨_, -, h', -⟩ | ⟨_, -, h', -⟩ | ⟨_, -, h', -⟩ | ⟨S', -, -, -, -, -, -, hp⟩
    · exact absurd (h'.symm.trans hpc) n14
    · exact absurd (h'.symm.trans hpc) n24
    · exact absurd (h'.symm.trans hpc) n34
    · exact hp _ ⟨rfl, retWith_rsp _ _ _, cmp_post S' _, hdf.df⟩

end

/-! ## The step -/

/-- **`RunStepIn` with its instruction case off the library's places** (the internal premise `SeqOffLib`'s form of
`RunStepIn`, needed as long as the Bridge's `RunStepIn` does not say it): a step of the C library's
own code is no step of a claim; a claim reaches the library only by a call (`MemCallIn`). -/
def RunStepOff [Host] (lib : Int64 → Prop) (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  (¬ lib st.pc ∧ step1In exe Rd Wr st post) ∨ MemCallIn rt Rd Wr st post

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **A call of `memcpy`, `memmove`, `memset` or `bcmp` is a step within `R`**, the library's calls being
`MemCalls`, when `R` gives agreement on the caller's `Rd` and `Wr` and holds again after equal writes in `Wr`, the
bytes of `Wr` are listed, none is a byte of `F`, and no state of the library in `Lg` owns one. The call leaves the
library's state as it is. That the call reads `memRd` unchanged while it runs, and that no other thread reads
`memWr` meanwhile, is `Atomic`'s: the rely `R` that the others keep gives the first (`Ag Rd Wr` on every move of
theirs). `LibApart` is an OPEN premise, for P.02's certificate to prove from the checked layout. -/
theorem stepAt_mem {rt : Runtime} (hC : MemCalls rt Call) (hA : LibApart) (hlib : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) {Rd Wr : BitVec 64 → Prop}
    {wl : List (BitVec 64)} (hAg : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {P : MachineState → Prop}
    (h : MemCallIn rt Rd Wr s P) : StepAt lib Call Spawn tb F R Lg s P := by
  obtain ⟨hpc, hrd, hwr, hin⟩ := memIn hA h
  refine .inr ⟨hlib _ hpc, hA.ne.2.2.2.2.2.1 _ hpc, fun g d hg hd ↦ ?_⟩
  obtain ⟨hcr, hcw, hiff, -⟩ := hC tb g s hpc
  obtain ⟨-, hcw', hiff', -⟩ := hC tb g (view s d) hpc
  have hag := hAg _ _ hd
  -- the call from `s`, within its contract's frame, from the view
  have hv := Call.agree tb g s _ d
    ((hiff fun _ st' ↦ P st' ∧ SameOutside s.data.dmem st'.data.dmem (memWr rt s)).2 (memCallIn_frame hin))
    fun q hq ↦ hag q (by rw [hcr, hcw] at hq; exact hq.imp (hrd q) (hwr q))
  have hv2 := memCallIn_frame ((hiff' _).1 hv)
  have hwv : ∀ q, Call.wr tb g (view s d) q → Wr q := fun q hq ↦ hwr q (by rw [hcw'] at hq; exact hq)
  refine ⟨fun g' st' o hs ↦ hsp _ _ _ _ _ _ hs hpc, fun q hq hFq ↦ hF q hFq (hwv q hq),
    fun q hq ↦ hM g hg q (hwv q hq), ?_, ⟨wl, fun q hq ↦ hwl q (hwv q hq)⟩, hRo,
    fun Q hQ ↦ (hiff' Q).2 (memCallIn_mono ?_ hv2)⟩
  · obtain ⟨st', hfs, hst'⟩ := memRet hA ((hiff' _).1 hv)
    exact ⟨g, st', hfs, fun _ h ↦ h, fun Q hQ ↦ hst' (Q g) ((hiff' Q).1 hQ)⟩
  rintro st' ⟨⟨s₁, ⟨hP, hso1⟩, hpc', hdata, hag1⟩, hso2⟩
  refine hQ g st' (fun _ _ h ↦ h) ⟨s₁.data, by rw [hpc']; exact hP, hW _ _ _ _ hd
    (fun q hq ↦ hso1 q fun hw ↦ hq (hwr q hw)) (fun q hq ↦ hso2 q fun hw ↦ hq (hwr q hw)) fun q hq ↦ ?_, hdata⟩
    fun q hq ↦ hso2 q fun hw ↦ hF q hq.1 (hwr q hw)
  by_cases hc : memRd rt s q ∨ memWr rt s q
  · exact hag1 q (by rw [hcr, hcw]; exact hc)
  · have h1 : s₁.data.dmem.get? q = s.data.dmem.get? q := hso1 q fun h' ↦ hc (.inr h')
    have h2 : st'.data.dmem.get? q = d.get? q := hso2 q fun h' ↦ hc (.inr h')
    rw [h1, h2]
    exact hag q hq

/-- **A call of `memcpy`, `memmove`, `memset` or `bcmp` reads atomically**, the library's calls being `MemCalls`,
when `R` gives agreement on the caller's `Rd` and `Wr`: it reads `memRd`, within `Rd`, on which memories related by
`R` agree, and writes `memWr`, within `Wr`. That no other thread reads `Wr` while it runs is `Atomic`'s premise on
the others. -/
theorem atomAt_mem {rt : Runtime} (hC : MemCalls rt Call) (hA : LibApart) (hlib : ∀ pc, MemPc pc → lib pc)
    {Rd Wr : BitVec 64 → Prop}
    (hAg : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂) {s : MachineState} {P : MachineState → Prop}
    (h : MemCallIn rt Rd Wr s P) : AtomAt lib Call tb Wr Rd R Lg s := by
  obtain ⟨hpc, hrd, hwr, -⟩ := memIn hA h
  intro g d _ _
  obtain ⟨hcr, hcw, -⟩ := hC tb g (view s d) hpc
  have hr : ∀ q, Reads lib Call tb g s d q → Rd q := fun q hq ↦ by
    rcases hq with ⟨-, hq⟩ | ⟨hl, -⟩
    · rw [hcr] at hq
      exact hrd q hq
    · exact absurd (hlib _ hpc) hl
  refine ⟨.inr fun q hq d₁ d₂ hR ↦ hAg _ _ hR q (.inl (hr q hq)), fun _ q hq _ ↦ hwr q ?_, hr⟩
  rw [hcw] at hq
  exact hq

omit [Host] in
/-- Every address, listed. -/
theorem mem_allAddrs (q : BitVec 64) : q ∈ (List.range (2 ^ 64)).map (BitVec.ofNat 64) :=
  List.mem_map.mpr ⟨q.toNat, List.mem_range.mpr q.isLt, by simp⟩

/-- **A run of the sequential proofs is a run within `R` that reads atomically** (`step1In` to `step1Acc`,
`MemCallIn` by `stepAt_mem` and `atomAt_mem`): each step of a run under `RunStepIn` within `Rd` and `Wr` is a step
within any rely `R` that gives agreement on `Rd` and `Wr` and holds again after equal writes in `Wr`, none of whose
bytes is in `F` and none of which a state of the library in `Lg` owns; it reads only bytes of `Rd`, and its library
calls write only bytes of `Wr`. The library's places hold none of the program's code. `LibApart` is an OPEN premise,
for P.02's certificate. -/
theorem eventually_runStepIn {rt : Runtime} (hC : MemCalls rt Call) (hA : LibApart)
    (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) {Rd Wr : BitVec 64 → Prop}
    (hAg : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hF : ∀ q, F q → ¬ Wr q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (RunStepOff lib Host.exe rt Rd Wr) Q s) : Eventually (StepA lib Call Spawn tb F Wr Rd R Lg) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    rcases hs with ⟨hl, hs⟩ | hs
    · exact .step s mid (Lift.stepA_of_acc hAg hW (fun q _ ↦ mem_allAddrs q) hF hl (step1Acc_iff.mpr hs)) ih
    · exact .step s mid ⟨stepAt_mem hC hA hlibM hsp hAg hM hRo hW (fun q _ ↦ mem_allAddrs q) hF hs,
        atomAt_mem hC hA hlibM hAg hs⟩ ih

end

end ProverAsm.Threads.Site
