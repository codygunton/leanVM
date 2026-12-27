module

public import ProverAsm.Commit.X64.Keep.CallTpDispatch
public import ProverAsm.Commit.X64.Keep.ImageGather
public import ProverX64V3Clmul.Ntt.Transform.TpInline
import ProverAsm.Heavy

/-!
# `transform`'s first call on the transpose's inline path: through the closure's call

`first_call_transpose_inline`: `first_call_transpose_dispatch` with its inline path run on, from directive 424 through
the call of the transpose's task closure to its return (425), where every tile of the output is made from the message at
424 (`Call.InlinedT`). The pool's path (305) and the gathered passes' call (438) are as that theorem leaves them. It is
for `transform`'s first invocation only.

**The stack bound** `hInl : S' + 856 ≤ Sr` is a premise that no caller gives yet. `Sr` is `transform`'s stack, and `S'`
the largest need of the closure's callees (`TlmCallees`: `memcpy`, `memset`, `__tls_get_addr`, `register` and `pcs`'s
`do_reserve_and_handle`). The `856` bytes are

- `624` for `transform`: its frame, with the return address of the call;
- `176` for the closure (`tlmFrame`): six pushes, `120` bytes, and the return address of a call;
- `56` for the frame of `register`, which `tlmStack` counts apart from `S'`.

**The other open inputs** are `hvt` and `htab`, as in `first_call_drain`: the dispatcher's `IN_TASK` byte is not in the
`call` slot of the gathered job's vtable, and in none of `transform`'s tables. `ImageSource` gives the `tls_index`
(`first_scratchTls`), and `TlmCallees` is a premise.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k kt kc : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **From `commit_keeping`'s start through the transpose's inline call in `transform`'s first invocation**: a stop; the
closure's return at 425 with the output made, from a state `s0` at 424; the pool's path at 305; or the gathered passes'
call at 438, before it runs. The premise `hInl` is the stack bound (the module's docstring). -/
theorem first_call_transpose_inline (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kc)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hI : ImageSource S σ0 T cell sc m0)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hvt : 2 ≤ T → ¬ InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (htab : ∀ t ∈ transformTables, ¬ InRange (addrOf t.1) t.2.length (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    {Sn Sd Sa Sc S' : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S)
    (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hSc : Sc + 624 ≤ Sr)
    (hInl : S' + 856 ≤ Sr) (hcal : ProverX64V3Clmul.Ntt.Transpose.TlmCallees rt S' (sc.tbs 0))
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
          ((∃ s0, c.Lands kt ProverX64V3Clmul.Ntt.Transform.c424
                (c.InlT Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s0 ∧
              ∃ σ1, c.InlinedT kt S' σ1 s0.data s) ∨
            c.Lands kt ProverX64V3Clmul.Ntt.Transform.c305
              (c.PoolT Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s ∨
            ∃ g, c.AtTls kt g s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  refine (first_call_transpose_dispatch hp hpt h ho hcx hSn hnew hSd hstd hSa hmal hSr hSc hC hJR).bind fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, ⟨g, hA⟩ | hrest⟩ | hstop
  · have hsh := first_offShared h ho hSr hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl rfl rfl rfl rfl rfl rfl
    have hit := first_itOk h ho hSr (by omega) hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl
    have hsp := first_pubShared (Ss := Ss) h ho hSr hvt hs hrt (j pin) (Jb pin) (H pin)
    have hsi := first_inlShared h ho hSr htab hs (hJR pin hs.1) σ lines
    have htl := first_scratchTls (Ss := Ss) h hI hSr hs hrt (j pin) (Jb pin) (H pin)
    have hstk : ProverX64V3Clmul.Ntt.Transpose.tlmStack S' + 624 ≤ Sr := by
      show 176 + 56 + S' + 624 ≤ Sr
      omega
    refine (ProverX64V3Clmul.Ntt.Transform.Call.InlT.transposed hpt hpc hcal hc hit hSc hsh hsp hsi htl hstk hA).mono
      fun s2 h2 => ?_
    rcases h2 with h2 | h2
    · exact .inr h2
    · exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl ⟨s, ⟨g, hA⟩, h2⟩⟩
  · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr hrest⟩)
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_call_transpose_inline

end ProverAsm.Commit.X64.Keep
