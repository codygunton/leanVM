module

public import ProverAsm.Layout.X64.Build.FirstPowersCold
public import ProverAsm.Layout.X64.Build.Hole
import ProverAsm.Heavy

/-!
# `g_powers` on the ready route, 118 to 339, in the terms of C7.02

The build starts with a pool that is ready (`BuildPre`). `first_powers_ready` takes main's route to 339 (`front_runF`) to
what C7.02's `FirstPowers` says there: the powers' table at R13 (`KsAt` of `gPowers`), RSP and the arguments in memory
as at 118 (`BuildArgs.At`, the layout's 208 bytes in the frame among them), the runtime and the pool after the dispatch
(`DispatchRt`, no block freed, the scratches' lines as at the start), the powers' buffer live if it has a word; or a
stop of `Stp`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (gPowers)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {Stp : MachineState → Prop} [StopOk Stp a]

/-- **`g_powers` from the build's start (118) with a ready pool to `split_stack`'s start (339)**, in C7.02's terms: the
table at R13, RSP and the arguments as at the start, the runtime and the pool after the dispatch, the buffer live; or a
stop. -/
theorem first_powers_ready (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m0 ∧
        KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m0 st.data.dmem ∧
        ∃ σ', DispatchRt rt σ0 σ' pool wp cell T sc [] sc.lines m0 st.data ∧
          (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live)) ∨ Stp st)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  obtain ⟨hB0, hL⟩ := h.held
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hdet, hin, -, -⟩ := h
  have htk : ∀ b ∈ a.taken, b ∈ σ0.live := fun b hb ↦ hB0.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)
  refine (front_runF hp hpT hB0 hSr hmal htls hplt hd h40 hSd hbud).mono fun st hs ↦ hs.imp_left fun ⟨g, hA⟩ ↦ ?_
  obtain ⟨hB, -, -, h87, hD, σ, P, hbuf⟩ := hA.p
  obtain ⟨hks, hlive⟩ := powers_at hB0 hA hB hD hbuf
  have hat : a.At proveBuildLoc m0 st.data.dmem := args_only_mapped hdet fun q ⟨hq, hs⟩ ↦ by
    by_cases hf : InRange (rspOf m0) proveBuildLoc.frameBytes q
    · obtain ⟨i, hi, rfl⟩ := range_offset ((hin q hq).2.2.1 hf)
      exact layout339 hB0 hA hB h87 hi
    · exact (quiet_pl hB0 hS8 ⟨hq, hf, hs⟩).same P
  obtain ⟨r1, -, r3, r4, -, r6, -, r8⟩ := P.rt
  refine ⟨hA.pc, rsp_at339 hA, hks, hat, σ, ⟨r1, fun b hb _ _ ↦ P.live b hb, r3, r4,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb q hq ↦ .inl ?_,
    fun q hq ↦ (P.own q hq).imp_right .inl, r8⟩, hlive⟩
  refine (r6 b hb hnb q hq).resolve_right fun ⟨t, ht, hqt⟩ ↦ ?_
  have ht0 := htk t ht
  exact live_not_both r1.2.1 hb (P.live t ht0) (fun e ↦ hnb (e ▸ ht0)) hq hqt

end

#guard_axioms first_powers_ready

end ProverAsm.Layout.X64.Build
