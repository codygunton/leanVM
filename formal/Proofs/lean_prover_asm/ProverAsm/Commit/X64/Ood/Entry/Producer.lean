module

public import ProverAsm.Commit.X64.Ood.Entry.Data
public import ProverAsm.Commit.X64.Ood.Entry.Pre
public import ProverAsm.Commit.X64.Ood.Entry.Root
public import ProverAsm.Commit.X64.Ood.Entry.Walk
public import ProverAsm.Commit.X64.Ood.Named
public import ProverAsm.Commit.X64.HoleHeld
public import ProverAsm.Runtime.X64.ReserveStop.Handoff
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Transcript.X64Tier.AddRoot.Stop
import ProverAsm.Heavy

/-!
# `ood_sample`'s entry in `cpu::prove_execution` (`OodPre` at 3677)

`ood_entry`: from `commit_keeping`'s stop (3673) with its postcondition, the direction flag clear, and what
`prove_execution` knows at `commit_keeping`'s start (`CommitPre`, `OodEntry`), the machine reaches 3677 with `OodPre`, or
stops (`add_root`'s growth of the proof may fail). The sponge there has observed the commitment's root, and the root's
bytes end the proof. `entry_ood`: these four directives and `ood_sample` (`ood_named_libc`), from 3673 to 3748, under the
same premises. No clause of `OodPre` is a hypothesis: `CommitPre` and `OodEntry` speak of 3267 only.

`ood_entry_held` and `entry_ood_held` start from `commit_keeping`'s end (`CommitEnd`), which also has the blocks of the
`ProverData` and the hole left alone, and take `add_root`'s contract with the hole (`AddRootSpecH`). They keep both
facts
to the end (`AtOodHeld`, `OodStop`). A stop is a failed allocation when `ShortRun` holds.

`ood_entry_stop`: `ood_entry` with `add_root`'s stop on the path of its reserve call: the run reaches 3677, or it is at the
entry of that call with the cases of `reserve_stop`, a block going on to 3677. Both are cases of `ood_entry_gen`.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootSpec AddRootPost AddRootPre addRootStack rootObserved duplexStack DuplexSpec)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack evalParCalls)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **At 3677**: `OodPre`, the runtime at some `σ'`, the scratches with some lines, the proof in some block. -/
def AtOod [Kraken.Labels] (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (sponge : Sponge) (proof : List UInt8) (m0 m : MachineData) : Prop :=
  ∃ σ' lines buf cap, OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
    (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m

/-- **At 3677, with what the way left**: `OodPre` as in `AtOod`, what the way left from the start `m0` (`After`), the
hole left alone, the slots of `log_n` and the rate, and the `ProverData` at `2720`. -/
def AtOodHeld [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (sponge : Sponge) (proof : List UInt8) (pv : VecHdr) (m0 m : MachineData) : Prop :=
  ∃ σ' lines buf cap, OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
      (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
    After rt S σ0 T pool wp cell sc pv m0 σ' lines (buf, cap) m ∧ HoleKept m0 m ∧
    (frameWord m 120 = proveCommitLoc.logN m0 ∧ frameWord m 136 = proveCommitLoc.rate m0) ∧
    Keep.DataAt σ0 σ' T sc lines m0 msg [(buf, cap)] (frameAt m0 2720) m.dmem

/-- Observing a root leaves no challenge waiting. -/
theorem rootObserved_ground {sponge : Sponge} (h : sponge.ground = none) (root : Digest256) :
    (rootObserved sponge root).ground = none :=
  (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans
    ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans h)

section
variable [Host] {rt : Runtime} {S Sx : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 : MachineData} {k : Nat}

/-- **`ood_entryIn` with the message's address**: `ood_sample`'s stack is the commitment's message. -/
theorem ood_entry_msgIn {rt' : Runtime} {Stp : MachineState → Prop} {Cap : Nat → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hwk : ProverAsm.Contract.Commit.Room.Weaker rt rt')
    (hAR : AddRootSpecHIn Stp Cap rt rt' Sx proof ⟨pv, ⟨0, p⟩, []⟩)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : Keep.CommitEnd rt S σ0 T pool wp cell sc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      (AtOodHeld rt' S σ0 T pool wp cell sc msg sponge proof pv m0 s.data ∧
        proveOodLoc.stack s.data = proveCommitLoc.msg m0 ∧ WordsKept m0 s.data lateWords) ∧
      ∃ n, WordAt s.data.dmem (frameAt m0 960 + BitVec.ofNat 64 240) 8 n ∧ Cap n) ∨ Stp s)
      ⟨m1, Host.addrOf (k + 3673)⟩ := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  obtain ⟨σ1, lines, c, ⟨hbp, h13, h14⟩, ⟨w120, w160⟩, hroot, hdat, hhc⟩ := left_of_end hq
  have hfb : Fragment.fragBase m1 = Fragment.fragBase m0 := by
    show rspOf m1 - BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 8
    rw [c.rsp]
  have hfa : ∀ o, frameAt m1 o = frameAt m0 o := fun o => by unfold frameAt; rw [c.rsp]
  refine call_at hp (by rw [c.rsp]; exact e.frame.1) (by rw [c.rsp]; exact e.frame.2.1) (fun i hi => ?_)
    fun m2 hrsp hret hrdi hrsi hbp2 h132 h142 hdf2 hk hs => ?_
  · rw [hfb]
    exact (c.byte fun hr => (held_frag hRt hS e
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi : Fragment.InFrag m0 2888 _)).1 (.inl hr)).1
  have a : AtCall m0 m1 m2 := ⟨hrsp.trans hfb, hrdi.trans (hfa _), hrsi.trans (hfa _), hdf2.trans hdf, hk,
    by rwa [hfb] at hs⟩
  refine (hAR σ1 sponge [] (commitRoot m0 msg) m2 (root_pre h hSx e c a hroot)).mono
    fun s hs => hs.imp_left fun ⟨hpc, hrsp3, ⟨hpost, hhole⟩, hcap⟩ => ⟨hpc.trans hret, ?_, ?_⟩
  swap
  · rwa [a.rdi] at hcap
  replace h : CommitPre rt' S σ0 T pool wp cell sc proveCommitLoc msg m0 :=
    ⟨h.1, h.2.1, h.2.2.1, RtPre.weak hwk h.2.2.2.1, h.2.2.2.2⟩
  replace hRt := h.2.2.2.1
  replace c : Left rt' S σ0 T pool wp cell sc m0 σ1 lines m1 := { c with rt := dispatchRt_weak hwk c.rt }
  obtain ⟨σ2, pv', haft, hps, hdf3, hcs, hframe, hmade⟩ := root_after h hSx e c a hrsp3 hpost
  -- a frame word that neither the commitment nor `add_root` writes, and one that the commitment leaves
  have hword : ∀ o v, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) → WordAt m1.dmem (frameAt m0 o) 8 v →
      frameWord s.data o = v := fun o v h1 h2 hw => by
    have hw' : WordAt s.data.dmem (frameAt m0 o) 8 v := hw.of_agree fun i hi =>
      hframe o 8 h1 h2 _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
    show wordOf s.data.dmem (off (rspOf s.data) o) 8 = v
    rw [haft.rsp]
    exact hw'.2
  have hkeep : ∀ o, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) →
      (∀ s ∈ commitSlots, s.1 + s.2 ≤ o ∨ o + 8 ≤ s.1) → frameWord s.data o = frameWord m0 o := fun o h1 h2 h3 => by
    have hw0 : WordAt m0.dmem (frameAt m0 o) 8 (frameWord m0 o) :=
      ⟨e.frame.2.2.1.shift (o := o) (n' := 8) h1, rfl⟩
    exact hword o _ h1 h2 (hw0.of_agree fun i hi =>
      c.get_slot hRt hS e h1 h3 (ProverAsm.Transcript.X64Tier.inRange_add _ hi))
  have h120 := hword 120 _ (by decide) (by decide) w120
  have h136 := hkeep 136 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.1
  refine ⟨⟨σ2, lines, pv'.ptr, pv'.cap.toNat, oodPre_of_after haft hS h e hdf3
    ((hcs .rbp rfl).trans (hbp2.trans hbp)) ((hcs .r13 rfl).trans (h132.trans h13))
    ((hcs .r14 rfl).trans (h142.trans h14))
    (hkeep 1696 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.2)
    h136 h120 (hword 160 _ (by decide) (by decide) w160)
    (rootObserved_ground e.ground _) hps (root_inTask h hSx e c a hpost (c.inTask hS h e)), haft,
    root_hole hRt hS e hhc a hhole, ⟨h120, h136⟩,
    hdat.step (fun i hi => hframe 2720 168 (by decide) (by decide) _
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi)) fun r h0 hr _ => hmade r h0 hr⟩, ?_⟩
  refine ⟨congrArg (BitVec.ofNat 64) (hword 160 _ (by decide) (by decide) w160), haft.rsp, fun o ho i hi => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := lateWords_ok o ho
  exact (hframe o 8 h1 h2 _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)).trans
    (c.get_slot hRt hS e h1 h3 (ProverAsm.Transcript.X64Tier.inRange_add _ hi))

/-- **The producer of `OodPre`, from the runtime `rt` to `rt'`**: from `commit_keeping`'s stop to `ood_sample`'s start,
the proof's capacity there as `Cap` says. The run stops only where `add_root` does (`Stp`). -/
theorem ood_entryIn {rt' : Runtime} {Stp : MachineState → Prop} {Cap : Nat → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hwk : ProverAsm.Contract.Commit.Room.Weaker rt rt')
    (hAR : AddRootSpecHIn Stp Cap rt rt' Sx proof ⟨pv, ⟨0, p⟩, []⟩)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : Keep.CommitEnd rt S σ0 T pool wp cell sc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOodHeld rt' S σ0 T pool wp cell sc msg sponge proof pv m0 s.data ∧
      ∃ n, WordAt s.data.dmem (frameAt m0 960 + BitVec.ofNat 64 240) 8 n ∧ Cap n) ∨ Stp s)
      ⟨m1, Host.addrOf (k + 3673)⟩ :=
  (ood_entry_msgIn hp hwk hAR hSx h e hq hdf).mono fun _ hs => hs.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2.1, h3⟩

/-- The goal of `ood_entry`: 3677 with `OodPre`. -/
abbrev OodAt (k : Nat) (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (sponge : Sponge) (proof : List UInt8) (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = Host.addrOf (k + 3677) ∧ AtOod rt S T pool wp cell sc msg sponge proof m0 s.data

/-- **The producer of `OodPre`, with `add_root`'s part abstract**: `fin` is given `add_root`'s precondition at its entry
and what its return gives (`hQ`: 3677 with `OodPre`, and the slot of `log_n`), and says how the run goes from there. For any step relation `tr` of the function's own walk. -/
theorem ood_entry_genW {tr : MachineState → (MachineState → Prop) → Prop} {R : MachineState → Prop} (hW : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code k [] [3677] cA)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false)
    (fin : ∀ (σ1 : RtState) (m2 : MachineData),
      AddRootPre rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 →
      (∀ s : MachineState, (s.pc = retOf m2 ∧ rspOf s.data = rspOf m2 + 8#64 ∧
        AddRootPost rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 s.data) →
        OodAt k rt S T pool wp cell sc msg sponge proof m0 s ∧ frameWord s.data 120 = proveCommitLoc.logN m0) →
      Eventually tr R ⟨m2, Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym⟩) :
    Eventually tr R ⟨m1, Host.addrOf (k + 3673)⟩ := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  obtain ⟨σ1, lines, c, ⟨hbp, h13, h14⟩, ⟨w120, w160⟩, hroot⟩ := left_of_post hq
  have hfb : Fragment.fragBase m1 = Fragment.fragBase m0 := by
    show rspOf m1 - BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 8
    rw [c.rsp]
  have hfa : ∀ o, frameAt m1 o = frameAt m0 o := fun o => by unfold frameAt; rw [c.rsp]
  refine call_atW hW (by rw [c.rsp]; exact e.frame.1) (by rw [c.rsp]; exact e.frame.2.1) (fun i hi => ?_)
    fun m2 hrsp hret hrdi hrsi hbp2 h132 h142 hdf2 hk hs => ?_
  · rw [hfb]
    exact (c.byte fun hr => (held_frag hRt hS e
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi : Fragment.InFrag m0 2888 _)).1 (.inl hr)).1
  have a : AtCall m0 m1 m2 := ⟨hrsp.trans hfb, hrdi.trans (hfa _), hrsi.trans (hfa _), hdf2.trans hdf, hk,
    by rwa [hfb] at hs⟩
  refine fin σ1 m2 (root_pre h hSx e c a hroot) ?_
  intro s ⟨hpc, hrsp3, hpost⟩
  obtain ⟨σ2, pv', haft, hps, hdf3, hcs, hframe, -⟩ := root_after h hSx e c a hrsp3 hpost
  -- a frame word that neither the commitment nor `add_root` writes, and one that the commitment leaves
  have hword : ∀ o v, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) → WordAt m1.dmem (frameAt m0 o) 8 v →
      frameWord s.data o = v := fun o v h1 h2 hw => by
    have hw' : WordAt s.data.dmem (frameAt m0 o) 8 v := hw.of_agree fun i hi =>
      hframe o 8 h1 h2 _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
    show wordOf s.data.dmem (off (rspOf s.data) o) 8 = v
    rw [haft.rsp]
    exact hw'.2
  have hkeep : ∀ o, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) →
      (∀ s ∈ commitSlots, s.1 + s.2 ≤ o ∨ o + 8 ≤ s.1) → frameWord s.data o = frameWord m0 o := fun o h1 h2 h3 => by
    have hw0 : WordAt m0.dmem (frameAt m0 o) 8 (frameWord m0 o) :=
      ⟨e.frame.2.2.1.shift (o := o) (n' := 8) h1, rfl⟩
    exact hword o _ h1 h2 (hw0.of_agree fun i hi =>
      c.get_slot hRt hS e h1 h3 (ProverAsm.Transcript.X64Tier.inRange_add _ hi))
  exact ⟨⟨hpc.trans hret, σ2, lines, pv'.ptr, pv'.cap.toNat, oodPre_of_after haft hS h e hdf3
    ((hcs .rbp rfl).trans (hbp2.trans hbp)) ((hcs .r13 rfl).trans (h132.trans h13))
    ((hcs .r14 rfl).trans (h142.trans h14))
    (hkeep 1696 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.2)
    (hkeep 136 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.1)
    (hword 120 _ (by decide) (by decide) w120) (hword 160 _ (by decide) (by decide) w160)
    (rootObserved_ground e.ground _) hps (root_inTask h hSx e c a hpost (c.inTask hS h e))⟩, hword 120 _ (by decide) (by decide) w120⟩

/-- `ood_entry_genW` for the machine's step. -/
theorem ood_entry_gen {R : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false)
    (fin : ∀ (σ1 : RtState) (m2 : MachineData),
      AddRootPre rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 →
      (∀ s : MachineState, (s.pc = retOf m2 ∧ rspOf s.data = rspOf m2 + 8#64 ∧
        AddRootPost rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 s.data) →
        OodAt k rt S T pool wp cell sc msg sponge proof m0 s ∧ frameWord s.data 120 = proveCommitLoc.logN m0) →
      Eventually (step1 Host.exe) R ⟨m2, Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym⟩) :
    Eventually (step1 Host.exe) R ⟨m1, Host.addrOf (k + 3673)⟩ :=
  ood_entry_genW (walks_exe hp) hSx h e hq hdf fin

/-- **The producer of `OodPre`**: from `commit_keeping`'s stop to `ood_sample`'s start. -/
theorem ood_entry (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hAR : AddRootSpec rt Sx)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOod rt S T pool wp cell sc msg sponge proof m0 s.data) ∨ AtStop s) ⟨m1, Host.addrOf (k + 3673)⟩ :=
  ood_entry_gen hp hSx h e hq hdf fun σ1 m2 pre hQ =>
    (hAR σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 pre).mono fun s hs => hs.imp_left fun h => (hQ s h).1

/-- **`ood_entry`, with its stops**: from `add_root`'s contract for the committed root, whose stop is a failed allocation if `q` holds
(`add_root_stop`), the run reaches 3677 with `OodPre` and the commitment's `log_n` in the slot at RSP+120 that `ood_sample` reads
as its number of variables, or stops as `AllocStopIf q` says. -/
theorem ood_entry_allocIf {q : Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hAR : ∀ σ, SpecOrAllocIf q (Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym)
      (AddRootPre rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))
      (AddRootPost rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg)))
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOod rt S T pool wp cell sc msg sponge proof m0 s.data ∧ frameWord s.data 120 = proveCommitLoc.logN m0) ∨ AllocStopIf q s)
      ⟨m1, Host.addrOf (k + 3673)⟩ :=
  ood_entry_gen hp hSx h e hq hdf fun σ1 m2 pre hQ => (hAR σ1 m2 pre).mono fun s hs => hs.imp_left fun h =>
    ⟨(hQ s h).1.1, (hQ s h).1.2, (hQ s h).2⟩

/-- The run is at the entry of the reserve that `add_root` (placed at `ka`) calls, RDX `32`. -/
def AtRootReserve (kr ka : Nat) (s : MachineState) : Prop :=
  s.pc = Host.addrOf kr ∧ reg s.data .rdx = 32#64 ∧ retOf s.data = Host.addrOf (ka + 77)

/-- **The producer of `OodPre`, with `add_root`'s stop on the path of its reserve call**: from `commit_keeping`'s stop,
the machine reaches 3677 with `OodPre`, or is at the entry of `add_root`'s reserve call with the arms of `reserve_stop`
(`HandoffN`, one reserve call), the block arm going on to 3677. `add_root`'s contract is its stop-told-apart form
(`add_root_stop_spec`: `DuplexSpec`, the allocator's contracts at `Sr`, `Sr + 80 ≤ Sx`, the placements). -/
theorem ood_entry_stop {ka kr kf Sr : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpa : Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code ka)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hD : DuplexSpec) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hSr : Sr + 80 ≤ Sx)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (ProverAsm.Runtime.X64.ReserveStop.HandoffN kr kf (AtRootReserve kr ka)
      (OodAt k rt S T pool wp cell sc msg sponge proof m0) 1) ⟨m1, Host.addrOf (k + 3673)⟩ :=
  ood_entry_gen hp hSx h e hq hdf fun σ1 m2 pre hQ => by
    have hst := ProverAsm.Transcript.X64Tier.AddRoot.add_root_stop_spec_x hpa hpr hpf rt Sx hD hmal hre hSr σ1
      sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 pre
    rw [show Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym = Host.addrOf ka from
      hpa.label (j := 0) rfl]
    refine hst.mono ?_
    intro s hs
    rcases hs with r | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact ProverAsm.Runtime.X64.ReserveStop.HandoffN.of_q (hQ s r).1 1
    · have hc' : ProverAsm.Runtime.X64.ReserveStop.ReserveCases kr kf _
          (OodAt k rt S T pool wp cell sc msg sponge proof m0) s :=
        ProverAsm.Runtime.X64.ReserveStop.ReserveCases.bind (hc := h6) (fun r hr => .done _ (hQ r hr).1)
      exact Or.inr ⟨⟨h1, h3, h2⟩, _, h5.2.2.1, hc'⟩

/-- **`ood_entry` with the commitment's data and the hole held** (`CommitEnd`, `AddRootSpecH`, `AtOodHeld`): the only
stop is a failed allocation, if the proof is short. -/
theorem ood_entry_held (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hAR : AddRootSpecH rt Sx)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : Keep.CommitEnd rt S σ0 T pool wp cell sc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOodHeld rt S σ0 T pool wp cell sc msg sponge proof pv m0 s.data) ∨ AllocStopIf (proof.length < 2 ^ 61) s)
      ⟨m1, Host.addrOf (k + 3673)⟩ :=
  (ood_entryIn hp ProverAsm.Contract.Commit.Room.Weaker.rfl (hAR.toIn _ _) hSx h e hq hdf).mono fun _ hs =>
    hs.imp_left fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩

/-- **The sizes for which 3673 to 3748 stops only at a failed allocation**: a short proof, few threads, and a stack of
at least `2^16` words (`mle_eval_par` cuts it in rows of `2^10`). -/
def ShortRun (T : Nat) (proof : List UInt8) (m0 : MachineData) : Prop :=
  proof.length + 32 < 2 ^ 61 ∧ FewThreads T ∧ 16 ≤ proveCommitLoc.logN m0

/-- The committed stack fits `mle_eval_par`. -/
theorem parFits_of (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (h16 : 16 ≤ proveCommitLoc.logN m0) :
    ProverAsm.Contract.Commit.MleEvalPar.ParFits msg.length (proveCommitLoc.logN m0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨L, hL, -, h64⟩, -⟩ := h
  have h2 : 2 ^ 6 * 2 ^ (proveCommitLoc.logN m0 - 6) = 2 ^ proveCommitLoc.logN m0 := by
    rw [← pow_add]
    congr 1
    omega
  refine ⟨?_, by omega, ?_⟩
  · rw [hL, ← h2]
    exact Nat.mul_le_mul_right _ h64
  · rw [Nat.min_eq_right (by omega), hL]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) L)

/-- **From `commit_keeping`'s stop to `ood_sample`'s** (3673 to 3748), under `ood_entry`'s premises, `add_root`'s contract
among them, and those of `ood_spec_libc`: the placed code of `ood_sample`'s callees, the C library's contracts and
`drain`'s. The end is `ood_sample`'s postcondition from a state `m` with `OodPre` whose number of variables is the commitment's
`log_n`, or, for a short proof, few threads and sizes that `mle_eval_par`'s assertions take, a named stop of `rootStage`. -/
theorem entry_ood {kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {S0 Sr : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hAR : ∀ σ, SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym)
      (AddRootPre rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))
      (AddRootPost rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg)))
    (hSx : addRootStack Sx + 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      proveOodLoc.logN m = proveCommitLoc.logN m0 ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      StopIf (rootStage (failStage (evalParCalls km ke kp kf)))
        (proof.length + 32 < 2 ^ 61 ∧ FewThreads T ∧ ProverAsm.Contract.Commit.MleEvalPar.ParFits msg.length (proveCommitLoc.logN m0))
        ⟨m1, Host.addrOf (k + 3673)⟩ s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  refine (eventually_reaches (ood_entry_gen (R := fun s => (OodAt k rt S T pool wp cell sc msg sponge proof m0 s ∧
      frameWord s.data 120 = proveCommitLoc.logN m0) ∨ (StopIf (rootStage (failStage (evalParCalls km ke kp kf)))
        (proof.length + 32 < 2 ^ 61 ∧ FewThreads T ∧ ProverAsm.Contract.Commit.MleEvalPar.ParFits msg.length (proveCommitLoc.logN m0))
        ⟨m1, Host.addrOf (k + 3673)⟩ s ∨ ¬ Reaches ⟨m1, Host.addrOf (k + 3673)⟩ s)) hp hSx h e hq hdf fun σ1 m2 pre hQ =>
    (sub_from (G := rootStage (failStage (evalParCalls km ke kp kf)))
      (d := SubSite.place ProverAsm.Statement.TranscriptTier.addRootSym AllocStop) List.mem_cons_self
      (fun _ hr hs => (Classical.em _).imp (fun hc => ⟨hr, hs.2 (by have := hc.1; omega)⟩) fun hc => ⟨hc, hs.1⟩) (hAR σ1 m2 pre)).mono
      fun s hs => hs.imp_left (hQ s))).bind fun s ⟨hs, hr⟩ => ?_
  rcases hs with ⟨⟨hpc, σ', lines, buf, cap, hpre⟩, h120⟩ | hs
  swap
  · exact .done _ (.inr (hs.resolve_right fun h => h hr))
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  exact (ood_named_libc hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls hplt hdr
    hS0 hSd hSr σ' T pool wp { sc with lines := lines } _ _ buf cap msg htb hoff m hpre).mono
    fun s hs => hs.imp (fun ⟨h1, h2⟩ => ⟨h1, σ', lines, buf, cap, m, hpre, h120, h2⟩) fun hs => hs.imp
      (fun h => h.up hr (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)
      fun h => ⟨fun ⟨h1, h2, h3⟩ => h.1 ⟨by
        rw [List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact h1, h2, by
        rw [show proveOodLoc.logN m = proveCommitLoc.logN m0 from h120]
        exact h3⟩, h.2⟩

/-- **`entry_ood` with the commitment's data and the hole held** (3673 to 3748), under `ood_entry_held`'s premises,
`add_root`'s contract among them, and those of `ood_run_libc`: the placed code of `ood_sample`'s callees, the C
library's contracts and
`drain`'s. The end is `OodStop`, or a stop, which is a failed allocation when `ShortRun` holds. -/
theorem entry_ood_held {kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {S0 Sr : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hAR : AddRootSpecH rt Sx) (hSx : addRootStack Sx + 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : Keep.CommitEnd rt S σ0 T pool wp cell sc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧
      OodStop rt S σ0 T pool wp cell sc msg sponge proof m0 s.data) ∨ AllocStopIf (ShortRun T proof m0) s)
      ⟨m1, Host.addrOf (k + 3673)⟩ := by
  refine (ood_entry_held hp hAR hSx h e hq hdf).bind fun s hs => ?_
  rcases hs with ⟨hpc, σ', lines, buf, cap, hpre, ha, hho, hw, hdat⟩ | hs
  swap
  · exact .done _ (.inr (hs.weaken fun hc => by have := hc.1; omega))
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  exact (ood_run_libc hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls hplt hdr
    hS0 hSd hSr σ' T pool wp { sc with lines := lines } _ _ buf cap msg htb hoff m hpre).mono
    fun s hs => hs.imp (fun ⟨h1, h2⟩ => ⟨h1, ood_stop (by omega) h e hpre ha hho hw hdat h2⟩) fun hs =>
      hs.weaken fun ⟨hc, hT, h16⟩ => ⟨by
        rw [List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact hc, hT, by
        rw [show proveOodLoc.logN m = proveCommitLoc.logN m0 from hw.1]
        exact parFits_of h h16⟩

end

end

#guard_axioms ood_entry_msgIn
#guard_axioms ood_entryIn
#guard_axioms ood_entry_gen
#guard_axioms ood_entry
#guard_axioms ood_entry_allocIf
#guard_axioms ood_entry_stop
#guard_axioms ood_entry_held
#guard_axioms parFits_of
#guard_axioms entry_ood
#guard_axioms entry_ood_held

end ProverAsm.Commit.X64.Ood.Entry
