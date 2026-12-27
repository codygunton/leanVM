module

public import ProverAsm.Commit.X64.Keep.CallDispatch
public import ProverX64V3Clmul.Ntt.Transform.GaShare
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the premise of its edges' facts at `commit_keeping`'s call

`first_offShared`: at `transform`'s first entry the dispatcher's `IN_TASK` byte is none that a dispatch reads, and no
worker's `SCRATCH` cell is on `transform`'s stack (`Call.OffShared`). `CommitPre` and `OodEntry` state both at
`commit_keeping`'s start; the pool's memory at the entry is the start's or a worker's record (`DispatchRt`). With it
`Call.InlAt.rt`, `Call.InlAt.env` and `Call.PoolAt.pool` apply at the ends of `first_call_dispatch`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Kraken.Labels]

/-- `Call.OffShared` for an invocation whose fields are named by equations. -/
theorem offShared_of {c : ProverX64V3Clmul.Ntt.Transform.Call} {pool wp cell : BitVec 64} {T off Sr : Nat}
    {tbs : Nat → BitVec 64} {m : MachineData} (h1 : c.pool = pool) (h2 : c.wp = wp) (h3 : c.T = T) (h4 : c.cell = cell)
    (h5 : c.sc.tbs = tbs) (h6 : c.sc.off = off) (h7 : c.m0 = m) (h8 : c.S = Sr) {it : BitVec 64}
    (hr : ∀ q, PoolReads pool wp T cell tbs off m.dmem q → q ≠ it)
    (hs : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ scratchRet m Sr q) :
    c.OffShared it := by
  subst h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨hr, hs⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

omit [Host] in
/-- **`transform`'s stack is on the start's**, its return address too. -/
theorem entry_scratch (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64} (hq : scratchRet d Sr q) : scratchRet m0 S q := by
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub']; omega), hsub'] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **The premise of the edges' facts at `transform`'s first entry**: the dispatcher's `IN_TASK` byte is none that a
dispatch reads, and no worker's `SCRATCH` cell is on the call's stack. -/
theorem first_offShared (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {c : ProverX64V3Clmul.Ntt.Transform.Call} (h1 : c.pool = pool) (h2 : c.wp = wp) (h3 : c.T = T)
    (h4 : c.cell = cell) (h5 : c.sc.tbs = sc.tbs) (h6 : c.sc.off = sc.off) (h7 : c.m0 = e.data) (h8 : c.S = Sr) :
    c.OffShared (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hin : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    ProverX64V3Clmul.Ntt.Transform.self_one _
  -- the shared memory at the start is apart from the entry's regions, the byte's among them
  have shared : ∀ q, DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q →
      q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel := fun q hq e => by
    rw [e] at hq
    exact (ho.frame.sharedApart.2.2.2.1 _ hq).2.2.2
      ⟨Ood.Entry.itR sc, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)), hin⟩
  have cell_mem : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      InRegions (sc.regions T) q := fun i hi q hq =>
    ⟨(scratchCell (sc.tbs i) sc.off, scratchCellBytes),
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  refine offShared_of h1 h2 h3 h4 h5 h6 h7 h8 (fun q hq => ?_) fun i hi q hq hc =>
    ho.frame.stackScratch (entry_scratch hstk hSr hrsp hc) (cell_mem i hi q hq)
  rcases hq with (hq | hq) | ⟨i, hi, hq⟩
  · -- the pool's memory at the entry: the start's, or a worker's record
    rcases hrt.2.2.2.1 q hq with hq' | ⟨i, h0, hi, hq'⟩
    · exact shared q (.inl (.inl hq'))
    · exact shared q (.inr (.inr ⟨hq.1, .inl ⟨i, h0, hi, .inl hq'⟩⟩))
  · exact shared q (.inl (.inr hq))
  · intro e
    rw [e] at hq
    exact ho.scratch _ (cell_mem i hi _ hq) ⟨Ood.Entry.itR sc, List.mem_append_right _ hmem, hin⟩

end

end

#guard_axioms entry_scratch
#guard_axioms first_offShared

end ProverAsm.Commit.X64.Keep
