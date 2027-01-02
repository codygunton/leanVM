module

public import ProverAsm.Contract.Prove.ColdRun
public import ProverAsm.Runtime.X64.DispSite.ColdSite
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.Disp.Sites
public import ProverAsm.Layout.X64.Build.Disp.Site3
public import ProverAsm.Layout.X64.Build.Fences
import ProverAsm.Contract.Prove.ReadyState
import ProverX64V3Clmul.Shim.ProgramNew.Kit
public meta import ProverAsm.Runtime.X64.DispSite.ColdSite
import ProverAsm.Heavy

/-!
# The build's first dispatch sets the pool up (x86-64)

`cold_pool`: at a test of `POOL` in the build, with no pool and two threads or more, the code goes to a stop inside the
setup or
to the instruction after the test, with the pool that the setup made (`ColdEnd`). The facts at the test are the build's
own
(`PastLAt (some n)`). `coldOk` checks the site's code: the test, the call, the jump back. `site2c` and `site3c` are the
sites of
the pad tail and of `run` from the instruction after the test, for the rest of the dispatch.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.X64.Build.T
open ProverAsm.Runtime.X64.DispSite (cold_site_callOf SetupNamed ColdEnd PoolUpAt keptRegs)
open ProverX64V3Clmul.DispKit (initOk jmpOk onceS callS)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **A cold site's code**: from the test of `POOL` at `s` the setup is called, it returns to `back`, and the code goes
on at `s'`. -/
def coldOk (s back s' : Nat) : Bool :=
  match run code jt [s'] s (onceS 2904), run code jt [s'] back (callS 2904) with
  | some a, some b => initOk poolInitLabel keptRegs back a && jmpOk s' keptRegs b
  | _, _ => false

/-- What the build wants of the place of a new pool. -/
def PlAt [Host] (tb : BitVec 64) (off : Nat) (σ : RtState) (line : BitVec 64 × Nat) (T : Nat)
    (p wp : BitVec 64) (d : DataMem) :
    Prop :=
  PoolPlaced σ T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ off line) d

/-- The pad tail's site from the instruction after its test of `POOL`. -/
def site2c : SiteC := { site2 with start := 1069 }

/-- `run`'s site from the instruction after its test of `POOL`. -/
def site3c : SiteC := { site3 with start := 1895 }

end

public section

theorem site2c_ok : SiteB site2c := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

theorem site3c_ok : SiteB site3c := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

theorem coldOk1 : coldOk 230 1312 233 = true := by heavy_decide

theorem coldOk2 : coldOk 1066 1471 1069 = true := by heavy_decide

theorem coldOk3 : coldOk 1892 7043 1895 = true := by heavy_decide

section
variable [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb
    : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List
      (BitVec 64 × Nat)} {q : BitVec 64}

/-- **`TABLES`' bytes stay** where no fill has built it. -/
theorem tab_kept (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
        (hq : TabB q) :
    d.dmem.get? q = m0.dmem.get? q := by
  have hT := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hm, hn⟩ := tab_firm h hq
  have hsr := Fragment.not_scratchRet_of_offStack h.rtPre.1 hT hq
  have hpl : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hy ↦ (pool_firm h hy hm).2 hq
  have hrg : ¬ InRegions (sc.regions T) q := fun hy ↦ h.scratchTables hy hq
  refine P.same q ?_
  rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | h1 | ⟨r, hr, h1⟩ | h1)
  · refine hsr ?_
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact hn (.inl (.inl h1))
  · exact unm_none h1 hm
  · exact hpl (.inl (.inl h1))
  · exact hpl (lateMem_bytes h1.1 h1.2)
  · exact hrg ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
  · exact hrg ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact hn (.inl (.inl h1))
  · exact unm_none h1 hm
  · by_cases hf : (rspOf m0).toNat ≤ q.toNat
    · refine hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_self, (frame_iff h).2 ?_⟩
      have := h.frame.inFrag_iff.1 h1
      omega
    · refine hsr ?_
      have h2 := h.frame.inFrag_iff.1 h1
      have h3 := h.rtPre.1.1
      have h4 := h.frame.1
      unfold scratchRet
      rw [Sym.inRange_iff
          (by have : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1; rw [Fragment.sub_toNat h3]; omega),
          Fragment.sub_toNat h3]
      omega
  · exact hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))), h1⟩
  · exact hn (.inr ⟨r, P.sub r hr, h1⟩)
  · exact h1

end

/-- A frame of `N` bytes with the 16 bytes below it is in the frame with the callees' stack. -/
theorem site_frame {R q : BitVec 64} {S N : Nat} (h1 : S ≤ R.toNat) (h2 : R.toNat + N ≤ 2 ^ 64) (h3 : 16 ≤ S)
    (hq : InRange (R - 16#64) (N + 16) q) : InRange (R - BitVec.ofNat 64 S) (S + N) q := by
  have e1 : (R - 16#64).toNat = R.toNat - 16 := Fragment.sub_toNat (n := 16) (by omega)
  have e2 := Fragment.sub_toNat h1
  rw [Sym.inRange_iff (by omega), e1] at hq
  rw [Sym.inRange_iff (by omega), e2]
  omega

section
variable [Host] {rt : Runtime} {S Si off n k : Nat} {σ0 σ : RtState} {pool wp cell tb : BitVec 64} {line : BitVec 64 ×
    Nat}
  {a : BuildArgs} {m0 : MachineData} {st : MachineState}

/-- **The build's first dispatch, with the setup's call and return named** (`SetupNamed`), from its test of `POOL` to the instruction after the test. The memory at the test and the memory at the setup's call are two states of the run; `ColdEnd` relates them. -/
theorem cold_pool_call {Gs : MachineState → Prop} {c s back s' : Nat} [F : FenceAt c code jt [s']] (hp : PlacedBut c code k) (hok : coldOk s back s' = true)
    (hup : PoolUpAt rt Si tb off
    (PlAt tb off) Gs)
    (hl : ImageLink proveImage tb) (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hn : 2 ≤ n)
        (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S)
    (P : PastLAt (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0
      (coldScratch tb off line).lines [] (fun _ ↦ False) σ st.data)
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = rspOf m0) (hdf : st.data.df = false)
    (hi1 : s ∉ F.B := by decide +kernel) (hi2 : back ∉ F.B := by decide +kernel) :
    SetupNamed rt Si tb off n (PlAt tb off) Gs (fun o e ↦ ∃ (c b : MachineState) (σ' : RtState) (p wp' : BitVec 64), o = some (c, b, ⟨σ, line, σ', p, wp'⟩) ∧ e.pc = Host.addrOf (k + s') ∧ e.data.dmem = b.data.dmem ∧
      ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) st.data c.data e.data σ' p wp') st := by
  have hS8 : 8 ≤ S := by omega
  have Pa := P.toPast h
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := Fragment.sub_toNat (n := 16) (by omega)
  have nw : NoWrap (rspOf m0 - 16#64) (2888 + 16) := by unfold NoWrap; rw [e16]; omega
  have firm : ∀ {q}, (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 1 (coldScratch tb off line) a m0 q →
      (st.data.dmem.get? q).isSome ∧ ¬ σ.own q :=
    fun hx ↦ ⟨Pa.kept _ hx.2 hx.1, fun ho ↦ hx.2 (loose_own (Pa.own _ ho))⟩
  have fb : ∀ q, InRange (rspOf m0 - 16#64) (2888 + 16) q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ by
    rw [Sym.inRange_iff nw, e16] at hq
    by_cases hf : (rspOf m0).toNat ≤ q.toNat
    · exact firm (frame_firm h hS8 (.inl (h.frame.inFrag_iff.2 (by omega))))
    · refine firm (stack_firm h ?_)
      unfold scratchRet
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
      omega
  have hco := hc.past hl hi hS8 h Pa
  have hPr : (addrOf poolLabel, 16) ∈ imageRegions proveImage tb :=
    Obj.region (setupObj_in setup_sub_prove (o := .static (poolLabel, 16)) (by decide +kernel))
  have hgb : gPowBlocks st.data.dmem = gPowBlocks m0.dmem := gPowBlocks_same fun i hi ↦ tab_kept h hS8 P (inR _ hi)
  have hok' := hok
  unfold coldOk at hok'
  split at hok'
  swap
  · cases hok'
  rename_i lv lv' hw hw'
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 hok'
  refine cold_site_callOf (N := 2888) (hp.walkFrom hi1) (hp.walkFrom hi2) hw o1 hw' o2 hup hn hlt hl hpc hrsp hdf hco P.rt.2.2.1.topo
    (fun i hi ↦ (fb _ (inR _ hi)).1) nw (fun q hq ↦ (fb q hq).2) ?_ (by decide) h8 (fun m hr hd hk ↦ ?_) (fun b hb ↦ ?_)
    fun q hq ↦ ?_
  · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hlt hin ↦ ?_
    have h16 : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 i) := inR _ (by omega)
    generalize addrOf poolLabel + BitVec.ofNat 64 i = q at hin h16
    refine hi q ⟨(addrOf poolLabel, 16), hPr, h16⟩ ⟨(rspOf m0 - BitVec.ofNat 64 S, S + 2888), List.mem_cons_self, ?_⟩
    show InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 2888) q
    exact site_frame (N := 2888) h1 h2 (by omega) hin
  · exact setupStack_at hi h hSi Pa.own (hr.trans rfl) hd fun q hq ↦ hk q (firm (stack_firm h hq)).1
  · rw [hgb] at hb
    exact Pa.live b (ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live h.gpow hb)
  · rw [hgb]
    exact h.scratchGPow ⟨_, List.mem_flatMap.2 ⟨0, List.mem_range.2 Nat.one_pos,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩

/-- **The build's first dispatch**, from its test of `POOL`: to a stop inside the setup, or past the test with a pool.
The memory at
the test and the memory at the setup's call are two states of the run; `ColdEnd` relates them. -/
theorem cold_pool {Gs : MachineState → Prop} {c s back s' : Nat} [F : FenceAt c code jt [s']] (hp : PlacedBut c code k) (hok : coldOk s back s' = true)
    (hup : PoolUpAt rt Si tb off
    (PlAt tb off) Gs)
    (hl : ImageLink proveImage tb) (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hn : 2 ≤ n)
        (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S)
    (P : PastLAt (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0
      (coldScratch tb off line).lines [] (fun _ ↦ False) σ st.data)
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = rspOf m0) (hdf : st.data.df = false)
    (hi1 : s ∉ F.B := by decide +kernel) (hi2 : back ∉ F.B := by decide +kernel) :
    Eventually (step1 Host.exe) (fun e ↦ Gs e ∨ (e.pc = Host.addrOf (k + s') ∧
      ∃ m σ' p wp', ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) st.data m e.data σ' p wp')) st :=
  (cold_pool_call hp hok hup hl hi hc h hn hlt h8 hSi P hpc hrsp hdf hi1 hi2).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
    fun _ _ _ _ _ ⟨_, _, σ', p, wp, _, h1, _, h2⟩ ↦ .inr ⟨h1, _, σ', p, wp, h2⟩

end

end

#guard_axioms cold_pool_call
#guard_axioms cold_pool
#guard_axioms site2c_ok
#guard_axioms site3c_ok
#guard_axioms coldOk1
#guard_axioms coldOk2
#guard_axioms coldOk3

end ProverAsm.Layout.X64.Build.Disp
