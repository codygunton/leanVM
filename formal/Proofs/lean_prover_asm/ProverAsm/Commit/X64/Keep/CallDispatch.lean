module

public import ProverAsm.Commit.X64.Keep.CallTlsRun
public import ProverX64V3Clmul.Ntt.Transform.GaPass
import ProverAsm.Heavy

/-!
# `transform`'s first call: from `__tls_get_addr`'s return to its first dispatch

`first_call_dispatch`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first invocation
one of three places:

- directive 196 (`c196`), the path that does not read the lanes, unchanged;
- directive 728 (`c728`, `Call.InlAt`): the inline call of the first gathered pass's task closure, before it runs, with
  fewer than two tasks or one thread;
- directive 619 (`c619`, `Call.PoolAt`): the pool's path, before `POOL` is read, with two tasks and two threads or more.

At the last two `IN_TASK` is set (region `7`'s word), the job's environment is in the frame, and memory, the runtime and
the registers are as `Call.DAt` and the cut say. Neither the closure nor the pool's code is run.

**The premises** are `first_call_tls_run`'s. `first_itOk` gives the facts on the `IN_TASK` byte that the code's write
needs (`Call.ItOk`), from `CommitPre` and `OodEntry`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Kraken.Labels]

/-- `Call.ItOk` for an invocation whose entry's data and runtime state are named by equations. -/
theorem itOk_of {c : ProverX64V3Clmul.Ntt.Transform.Call} {σ : RtState} {m : MachineData} (hσ : c.σ = σ)
    (hm : c.m0 = m) {it : BitVec 64}
    (h1 : ¬ InRegions [(rspOf m - BitVec.ofNat 64 624, 624 + 16), (reg m .rdx, 33), (reg m .rsi, 48),
      (reg m .r8, 32), (reg m .rdi, 48), (addrOf topologyLabel, 20)] it)
    (h2 : ¬ σ.own it) (h3 : (m.dmem.get? it).isSome) (h4 : GotApart it 1) : c.ItOk it := by
  subst hσ hm
  exact ⟨h1, h2, h3, fun l hl i hi e => h4 l hl i hi (by
    rw [← e]
    exact ProverX64V3Clmul.Ntt.Transform.self_one it)⟩

end

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **`transform`'s first invocation's arguments**: the window, the source, the table and the result are slots of
`prove_execution`'s frame. -/
theorem first_args {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) :
    reg e.data .rdx = frameAt m0 320 ∧ reg e.data .rsi = frameAt m0 1712 ∧ reg e.data .r8 = frameAt m0 240 ∧
      reg e.data .rdi = frameAt m0 480 := by
  obtain ⟨-, -, -, -, g, st, hA, -, hm⟩ := hs
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hdi, hsi, hdx, -, h8, -⟩ := wL_regs
  exact ⟨reg_frame hA hrs hm hdx (o := 320) rfl, reg_frame hA hrs hm hsi (o := 1712) rfl,
    reg_frame hA hrs hm h8 (o := 240) rfl, reg_frame hA hrs hm hdi (o := 480) rfl⟩

/-- **The dispatcher's `IN_TASK` byte at `transform`'s first entry**: in none of the call's regions, none of the
runtime's, data memory, in none of the runtime's GOT slots. -/
theorem first_itOk (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {c : ProverX64V3Clmul.Ntt.Transform.Call} (hσ : c.σ = σ) (hm : c.m0 = e.data) :
    c.ItOk (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hin : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    ProverX64V3Clmul.Ntt.Transform.self_one _
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hmem hin
  obtain ⟨hns, -, hnf⟩ := Ood.Entry.reg_off hstk hS ho hmem hin
  have hP : Prot σ0 T sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel) := ⟨hoff.2.1, hsome, hoff.2.2.1⟩
  obtain ⟨hdx, hsi, h8, hdi⟩ := first_args hs
  -- a slot of the frame has none of its bytes
  have slot : ∀ {o n : Nat}, o + n ≤ 2888 → ¬ InRange (frameAt m0 o) n (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    fun hon hq => hnf (hF.inFrag_slot hon hq)
  refine itOk_of hσ hm ?_ (hP.not_own hrt) ?_ (ho.regs.entry (Ood.Entry.held_mem hmem)).2.2
  · rintro ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · -- the frame is on the stack, the return address and the stack argument are in `prove_execution`'s frame
      have hb := Fragment.fragBase_toNat (m := m0) (by omega)
      have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
      have hS1 : 8 + Sr ≤ (rspOf m0).toNat := by omega
      have hsub : (rspOf e.data - BitVec.ofNat 64 624).toNat = (rspOf m0).toNat - 8 - 624 := by
        rw [hrsp, Fragment.sub_toNat (by rw [hb]; omega), hb]
      have hq1 : InRange (rspOf e.data - BitVec.ofNat 64 624) (624 + 16) (sc.tbs 0 + addrOf inTaskDtpoffLabel) := hq
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hq1
      by_cases hlt : InRange (rspOf e.data - BitVec.ofNat 64 624) 624 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
      · exact hns (frame_scratch hstk hSr hfr hrsp hlt)
      · rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hlt
        have hfb : proveCommitLoc.frameBytes = 2888 := rfl
        refine hnf (hF.inFrag_iff.mpr ⟨?_, ?_⟩) <;> omega
    · rw [hdx] at hq
      exact slot (o := 320) (n := 33) (by decide) hq
    · rw [hsi] at hq
      exact slot (o := 1712) (n := 48) (by decide) hq
    · rw [h8] at hq
      exact slot (o := 240) (n := 32) (by decide) hq
    · rw [hdi] at hq
      exact slot (o := 480) (n := 48) (by decide) hq
    · -- `TOPOLOGY` is shared memory, apart from the entry's regions
      exact (ho.frame.sharedApart.2.2.2.1 _ (.inl (.inr (.inl hq)))).2.2.2
        ⟨Ood.Entry.itR sc, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)), hin⟩
  · rw [first_held h hS ho hs hmem hin]
    exact hsome

/-- `Call.to_dispatch` for an invocation whose entry's data, runtime state and stack are named by equations. -/
theorem to_dispatch_of {c : ProverX64V3Clmul.Ntt.Transform.Call} {σ : RtState} {m : MachineData} {Sc : Nat}
    (hp : ProverX64V3Clmul.Ntt.Transform.Pre c)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt) (hσ : c.σ = σ)
    (hm : c.m0 = m) (hS : c.S = Sr) {it tb : BitVec 64} (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf m) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet m Sr q) (hSc : Sc + 624 ≤ Sr)
    (he : it = tb + addrOf inTaskDtpoffLabel) {s0 s : MachineState} (hA : c.AfterTls kt Sc tb s0 s)
    (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe)
      (fun s' => c.Lands kt ProverX64V3Clmul.Ntt.Transform.c728 (c.InlAt Sc it) s' ∨
        c.Lands kt ProverX64V3Clmul.Ntt.Transform.c619 (c.PoolAt Sc it) s') s := by
  subst hσ hm hS
  exact ProverX64V3Clmul.Ntt.Transform.Call.to_dispatch hp hk hit harg hSc he hA hb

/-- **From `commit_keeping`'s start to `transform`'s first dispatch**: under `first_call_tls_run`'s premises, a stop, or
in `transform`'s first invocation directive 196, the inline call at 728 or the pool's path at 619, with the
dispatcher's `IN_TASK` byte at `sc.tbs 0`'s offset. -/
theorem first_call_dispatch (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa Sc : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hSc : Sc + 624 ≤ Sr)
    {tb : BitVec 64} {o : Nat} (hC : Contracts rt Sc tb cell o)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        (∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          ((∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
              ProverX64V3Clmul.Ntt.Transform.c196 c.P196 g s) ∨
            c.Lands kt ProverX64V3Clmul.Ntt.Transform.c728
              (c.InlAt Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s ∨
            c.Lands kt ProverX64V3Clmul.Ntt.Transform.c619
              (c.PoolAt Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hfr : 624 ≤ Sr := by omega
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := hC.2.1
  have hcell0 : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := h.2.2.2.2.1.1.2.2.2.2.1
  have htb : tb = sc.tbs 0 := by
    have e : tb + addrOf workerIdDtpoffLabel = sc.tbs 0 + addrOf workerIdDtpoffLabel := hcell.symm.trans hcell0
    have := congrArg (fun x : BitVec 64 => x - addrOf workerIdDtpoffLabel) e
    simpa only [BitVec.add_sub_cancel] using this
  refine (first_call_tls_run hp hpt h ho hcx hSn hnew hSd hstd hSa hmal hSr hSc hC hJR).bind fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, h196 | ⟨g, s0, -, hA, hb⟩⟩ | hstop
  · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl h196⟩)
  · have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
    have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet e.data Sr q :=
      fun _ hq => first_stackArg h hSr hrsp hrt hq
    rw [htb] at hb
    refine (to_dispatch_of (σ := σ) (m := e.data) (Sr := Sr) (Sc := Sc)
      (it := sc.tbs 0 + addrOf inTaskDtpoffLabel) (tb := tb) hc hpt rfl rfl rfl
      (first_itOk h ho hSr hfr hs hrt rfl rfl) harg hSc (by rw [htb]) hA hb).mono fun s2 h2 => ?_
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr h2⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_args
#guard_axioms first_itOk
#guard_axioms first_call_dispatch

end ProverAsm.Commit.X64.Keep
