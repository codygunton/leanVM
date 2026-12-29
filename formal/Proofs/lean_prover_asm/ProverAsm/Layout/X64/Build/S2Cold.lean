module

public import ProverAsm.Layout.X64.Build.D1Cold
public import ProverAsm.Layout.X64.Build.S2Run
import ProverAsm.Heavy

/-!
# The build from 118 to 1038 with no pool

`cold_1038`: from the build's start with no pool to the pad tail's dispatch (1038), or a stop. With at most `4096`
words, or one thread, no dispatch comes
before 1038, and the facts are from the same start, with no pool. Else D1 sets the pool up (`d1_cold`), and
`split_stack` runs from a moved start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)

open ProverX64V3Clmul.DispKit (SetupStop)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss Si off n : Nat} {σ0 : RtState} {tb : BitVec 64}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line : BitVec 64 × Nat}
      {m0 : MachineData}
  {Stp : MachineState → Prop}

/-- **The build from its start (118) to `c1038` with no pool**, `n` threads detected: from the same start, or from a
moved start with a pool, or a stop. -/
theorem cold_1038 [∀ m, StopOk Stp (onFoot a m)] (hstop : ∀ e, SetupStop e → Stp e)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hup : PoolUpAt rt Si tb off (Disp.PlAt tb off)) (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hal : RustAllocSpec rt
    Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss) :
    Eventually (step1 Host.exe) (fun e ↦
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 c1038
        (PEAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0) k tb
          (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
      2 ≤ n ∧ MovedAt S σ0 tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦
          ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c1038
        (PE rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel) m1) g
            e) ∨ Stp e)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  refine (open_1038 (Stp := Stp) hp F.buildPre hSr hSs hmal htls hplt hal hfree hres hsort).bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨h2, g, -, hA⟩) | hs
  · exact .done _ (.inl (.inl hs))
  · have h2 : 2 ≤ n := h2
    refine (d1_cold hp hpT F hreads hl hc hup h2 hlt h8 hSi hd h40 hSd hbud hA).bind fun e he ↦ ?_
    rcases he with he | ⟨rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K, W, g, hB⟩
    · exact .done _ (.inr (hstop e he.1))
    · exact (s2_run (Stp := Stp) hp W.buildPre hSr hSs hmal hal hfree hres hsort hB).mono fun _ hx ↦
        hx.imp_left fun hx ↦ .inr ⟨h2, rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K, W, hx⟩
  · exact .done _ (.inr hs)

end

#guard_axioms cold_1038

end ProverAsm.Layout.X64.Build
