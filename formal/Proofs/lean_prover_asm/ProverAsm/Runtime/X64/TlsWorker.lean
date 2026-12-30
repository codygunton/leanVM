module

public import ProverAsm.Runtime.X64.TlsSite
public import Elf.X64.Sym.WalkIn
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# One thread-local pair on a worker, with the linker's move

On a worker the call of `__tls_get_addr` is one step for each return that the contract allows (`RtCallIn`).
`RtCallInOpen` is that step with any value in the return address's 8 bytes. The state after the move is one of these
returns, on the worker's own block `tb`. So the worker needs no function in place of the C library's (`worker_run`).
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

@[expose] public section

/-- **`RtCallIn` with any value in the return address's 8 bytes after `__tls_get_addr`.** Its other four cases are as they
are. The held diff puts this in place of `RtCallIn`. -/
def RtCallInOpen [Kraken.Labels] (rt : Runtime) (tb : BitVec 64) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m := st.data
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧
    NoWrap (reg m .rdi) 16 ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ InRange (reg m .rdi) 16 q → Rd q) ∧
    (∀ q, scratchRet m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ SlotAny m (TlsPost rt S σ tb m) m') m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ RtPre rt S σ m ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "posix_memalign" ∧ PosixMemalignPre rt S σ m ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧ (∀ q, InRange (reg m .rdi) 8 q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "malloc" ∧ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false) m st' → post st') ∨
  CallocIn rt Rd Wr st post

/-- One step of a worker's claim: an instruction, a call of a leaf function, or a call that uses the runtime's memory. -/
def WStep [Host] (rt : Runtime) (tb : BitVec 64) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  RunStepIn Host.exe rt Rd Wr st post ∨ RtCallInOpen rt tb Rd Wr st post

/-- The functions that a claim calls as one step. -/
def oneStepCalls : List Label :=
  ["memcpy", "memmove", "memset", "bcmp", "__cxa_thread_atexit_impl", "posix_memalign", "malloc", "calloc"]

/-- **A host on which the worker's pair is at `k`**, with the sizes 7 and 5: no function that a claim calls as one step is
at a place of the pair, and the table's entry of `__tls_get_addr` is none of the others. -/
structure WorkerHost [Host] (ld : Label) (k kp : Nat) : Prop where
  pair : (pairCode ld).IsInfixAt Host.prog k
  lea : Host.layout.size k = 7
  call : Host.layout.size (k + 1) = 5
  plt : NativeRustcX64.Placed pltEntry kp
  sepPair : ∀ l ∈ "__tls_get_addr@PLT" :: oneStepCalls, ∀ j < 2, Host.addrOf (k + j) ≠ Kraken.label! l
  sepPlt : ∀ l ∈ oneStepCalls, Kraken.label! "__tls_get_addr@PLT" ≠ Kraken.label! l

end

public section

/-- **The open step asks more of a claim than `RtCallIn`**: a claim that is right for each value in the 8 bytes is right for
the return address in them. So a pool contract whose premise has the open step assumes less. -/
theorem RtCallInOpen.strong [Kraken.Labels] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {P : MachineState → Prop} (h : RtCallInOpen rt tb Rd Wr st P) : RtCallIn rt tb Rd Wr st P := by
  rcases h with ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | h
  · exact .inl ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun st' ⟨a, b, c⟩ ↦
      h st' ⟨a, b, st'.data.dmem, c, fun _ _ ↦ rfl, fun _ h ↦ h⟩⟩
  · exact .inr h

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} {k kp : Nat}
  {ld : Label} {m : MachineData} {st s : MachineState}

theorem step1In_step1 (h : step1In Host.exe Rd Wr st P) : step1 Host.exe st P :=
  Kraken.Effects.AllAcc.all (step1Acc_iff.mpr h)

private theorem mem_pc (h : MemCallIn rt Rd Wr st P) : ∃ l ∈ oneStepCalls, st.pc = Kraken.label! l := by
  rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact ⟨_, by simp [oneStepCalls], h⟩

/-- At a place that is no entry of a called function, the worker's step is the model's instruction. -/
theorem wstep_instr (hn : ∀ l ∈ "__tls_get_addr@PLT" :: oneStepCalls, st.pc ≠ Kraken.label! l) (h : WStep rt tb Rd Wr st P) :
    step1 Host.exe st P := by
  rcases h with (h | h) | h
  · exact step1In_step1 h
  · obtain ⟨l, hl, e⟩ := mem_pc h
    exact absurd e (hn l (List.mem_cons_of_mem _ hl))
  · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      exact absurd h (hn _ (by simp [oneStepCalls]))

/-- **The table's entry does not run as plain instructions**: it reads the GOT slot, and the claim may not. -/
theorem plt_confined (hp : NativeRustcX64.Placed pltEntry kp) (hgot : ¬ Rd (gotAddr "__tls_get_addr")) :
    ¬ step1In Host.exe Rd Wr ⟨m, Kraken.label! "__tls_get_addr@PLT"⟩ P := by
  intro h
  have hp1 := hp.1
  unfold pltEntry at hp1
  have h0 := hp1.cons.1
  have h1 := hp1.cons.2.cons.1
  have e : Kraken.label! "__tls_get_addr@PLT" = Host.addrOf (kp + 1) := by
    rw [hp.label (j := 0) rfl, Nat.add_zero, Host.addrOf_succ h0]
    have : Host.layout.size kp = 0 := by unfold Kraken.Layout.size; rw [h0]
    rw [this]
    exact (Int64.add_zero _).symm
  have hz : 0 < Host.layout.size (kp + 1) := by
    unfold Kraken.Layout.size
    rw [h1]
    exact Host.layout.instrSize_pos _
  rw [e] at h
  unfold step1In Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf h1 hz)] at h
  simp only [Directives.interp, ← Host.addrOf_succ h1, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    AddrExpr.interp, ConstExpr.interp!, AllIn] at h
  unfold MachineData.load at h
  have ea : ∀ a b : Int64, BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits (a.toInt + 0 + (b - a).toInt)) = b.toBitVec :=
    fun a b ↦ by
      show BitVec.setWidth 64 (BitVec.ofInt 64 _) = _
      rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt, BitVec.ofInt_toInt,
        BitVec.ofInt_toInt, ← Int64.toBitVec_add]
      congr 1
      apply Int64.toBitVec_inj.mp
      rw [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ea] at h
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · refine hgot (h.1 _ (Nat.le_refl _) ?_)
    show _ < _ + _
    exact Nat.lt_add_of_pos_right (by decide)
  · exact hgot (h.1 _ (Nat.le_refl _) (BitVec.isLt _))

/-- **The state after the move is one of the returns that the open step allows**, from the state at the call. -/
theorem movRax_ret {S : Nat} {σ : RtState} {A : BitVec 64} {back : Int64} (ho : SiteOk tb ld m)
    (hA : (Kraken.label! ld).toBitVec = A) (hpre : RtPre rt S σ (called m A back)) (hdf : (called m A back).df = false) :
    RetOf (fun m m' ↦ SlotAny m (TlsPost rt S σ tb m) m') (called m A back) ⟨movRax m tb, back⟩ := by
  have hs : SameOutside m.dmem (called m A back).dmem (InRange (rspOf m - 8#64) 8) := sameOutside_storeInt _ _ _
  refine ⟨(retOf_called _ _ _).symm, ?_, (called m A back).dmem, ⟨⟨σ, ⟨⟨fun r hr ↦ ?_, fun _ _ h ↦ h⟩, hpre.2.1, hpre.2.2.1,
    fun _ _ ↦ rfl, fun _ h ↦ .inl h, hpre.2.2.2.2.1, rfl, rfl⟩, rfl, ?_, fun _ _ h ↦ h⟩, hdf⟩, ?_, ?_⟩
  · rw [rspOf_called, BitVec.sub_add_cancel]
    exact rspOf_movRax m tb
  · refine Eq.trans ?_ (saved_called m A back hr).symm
    exact get64_set64_ne _ _ fun h ↦ by subst h; exact absurd hr (by decide)
  · rw [rdi_called, (WordAt.of_agree (d' := (called m A back).dmem) (hA ▸ ho.offset) fun i hi ↦ hs _ (hA ▸ ho.apart i hi)).2]
    exact (rax_movRax m tb).trans (BitVec.add_zero _).symm
  · rw [rspOf_called]
    exact fun p hp ↦ (hs p hp).symm
  · intro p hp
    by_cases h : InRange (rspOf m - 8#64) 8 p
    · have := ho.stack (p - (rspOf m - 8#64)).toNat h
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    · exact (hs p h) ▸ hp

/-- **A worker's run with the linker's move at one pair**, `tb` the worker's own block. `Q` is any goal that is at no place
of the pair and not at the call's entry, as the next boundary of a segment. The claim may not read the GOT slot of
`__tls_get_addr` (`Conf.Good` asks it of each footprint).

As `pair_run`, this does not cover the deployed process: the run may end at a state of `Off`. -/
theorem worker_run (H : WorkerHost ld k kp) (hgot : ¬ Rd (gotAddr "__tls_get_addr"))
    (hQ : ∀ m, (∀ j < 2, ¬ Q ⟨m, Host.addrOf (k + j)⟩) ∧ ¬ Q ⟨m, Kraken.label! "__tls_get_addr@PLT"⟩)
    (h : Eventually (WStep rt tb Rd Wr) Q s) :
    Eventually (siteStep (WStep rt tb Rd Wr) (·.pc = Host.addrOf k) (Inside k) (MovFs0 tb))
      (fun s ↦ Q s ∨ Off (·.pc = Host.addrOf k) (fun s ↦ SiteOk tb ld s.data) (Inside k) s) s := by
  refine run_sites (fun s hpc ho ↦ ⟨⟨_, _, ho.self, rfl⟩, ?_⟩) h
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Host.addrOf k := hpc
  obtain rfl : w = tb.toNat := hw.2.symm.trans ho.self.2
  have hk := H.pair
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only
  rw [← pair_next H.pair H.lea H.call]
  generalize hA : (Kraken.label! ld).toBitVec = A
  have r1 : rspOf (rput m .rdi A) = rspOf m :=
    show (m.regs.set64 .rdi A).get64 .rsp = m.regs.get64 .rsp from get64_set64_ne _ _ (by decide)
  refine ⟨⟨rput m .rdi A, Host.addrOf (k + 1)⟩, fun P hP ↦ ?_, .step ((hQ _).1 1 (by decide)) (t := ⟨called m A (Host.addrOf (k + 2)),
    Kraken.label! "__tls_get_addr@PLT"⟩) (fun P hP ↦ ?_) (.step (hQ _).2 (fun P hP ↦ ?_) (.refl _))⟩
  · rw [← hA]
    exact pair_first hk H.lea P (wstep_instr (fun l hl ↦ H.sepPair l hl 0 (by decide)) hP)
  · unfold pairCode at hk
    have h2 := takes_interp hk.cons.2.cons.1 (by rw [H.call]; decide)
      (fun P ↦ (into_call (m := rput m .rdi A) (by rw [r1]; exact ho.stack) P).mp) P
      (wstep_instr (fun l hl ↦ H.sepPair l hl 1 (by decide)) hP)
    rw [r1] at h2
    exact h2
  · rcases hP with (h | h) | h
    · exact absurd h (plt_confined H.plt hgot)
    · obtain ⟨l, hl, e⟩ := mem_pc h
      exact absurd e (H.sepPlt l hl)
    · rcases h with ⟨S, σ, -, -, hpre, -, -, hdf, -, -, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact h _ (movRax_ret ho hA hpre hdf)
      all_goals exact absurd h (H.sepPlt _ (by simp [oneStepCalls]))

/-- **A segment that ends at the call**, as the claims' proofs give it, is a run of `WStep` to the next boundary. -/
theorem seg_run (h : Eventually (RunStepIn Host.exe rt Rd Wr) (fun s ↦ RtCallInOpen rt tb Rd Wr s Q) s) :
    Eventually (WStep rt tb Rd Wr) Q s := by
  induction h with
  | done s h => exact .step s Q (.inr h) fun _ ↦ .done _
  | step s mid h _ ih => exact .step s mid (.inl h) ih

end

end

end ProverAsm.Runtime.TlsRun
