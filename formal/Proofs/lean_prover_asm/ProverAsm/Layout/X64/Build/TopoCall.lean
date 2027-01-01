module

public import ProverAsm.Layout.X64.Build.TopoHead
public import ProverAsm.Layout.X64.Build.Disp.Cold
public import ProverAsm.Contract.Prove.ColdTopology
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverAsm.Runtime.X64.Topology.InitDf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.TopoHead
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `TOPOLOGY`'s setup on the build's cold route (215 to 218)

With `TOPOLOGY` not set at the start, `g_powers`' dispatch finds its `Once` word `3` at its test (215) and takes the slow
path (`.LBB325_210`, 1298): it calls `OnceLock<Topology>::initialize` (1300) and jumps back to `.LBB325_28` (218).

- `cTopoU_step`: from the test (`cTopoU`) to the slow path (`cTopoV`, 1298); the walk has no other leaf.
- `Along.tlsCore`, `ColdAt.alongCore`, `setupStack_atCore`: `Along.tls`, `ColdAt.along` and `setupStack_at` from
  `BuildPreCore`.
- `topo_call`: from the slow path to a stop of the setup's contract (`Stp`) or to 218, with the setup's call
  `c` named: the process still with no pool at `c` (`ColdAt`), the setup's stack, and its return (`TopoBack`):
  `TOPOLOGY` set with `T` threads.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.DispKit (AtSetupCall jmpOk callS cold_call)
open ProverAsm.Runtime.X64.DispSite (keptRegs)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wTopoU := run code jt [1298, 218] cTopoU.i cTopoU.S

/-- **The slow path of `TOPOLOGY`'s test** (`.LBB325_210`, 1298): `cTopoU`'s facts. -/
def cTopoV : Cut2 := { cTopoU with i := 1298 }

/-- The slow path's code: the call of the setup, returning to 1301, and the jump back to 218. -/
def topoCallOk : Bool :=
  match run code jt [218] 1298 (callS 2904), run code jt [218] 1301 (callS 2904) with
  | some a, some b => ProverX64V3Clmul.DispKit.coldOk topologyInitLabel keptRegs 1301 a && jmpOk 218 keptRegs b
  | _, _ => false

/-- **The setup's return**: the runtime at `σ'`, `TOPOLOGY` set with `T` threads (`TopologyInitDfIn`'s post). -/
def TopoBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' T, RtPost rt S σ σ'
      (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m m' ∧
    NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T m'.dmem ∧ T < 2 ^ 64 ∧ HoleKept m m' ∧ NewFromRt σ σ' m ∧
    StdUsable (σ.tls 0) m'.dmem ∧ RandomStatics m'.dmem ∧ m'.df = false

end

/-- **The test to the slow path**: the walk writes nothing of the frame but `dirtyF`. -/
theorem wTopoU_ok : edgeOk2 [] cTopoU cTopoV rD wTopoU.S0 dirtyF = true ∧ (dirtyFD ++ dirtyF).all (covered [] [] cTopoU cTopoV) = true := by
  decide +kernel

theorem topoCallOk_eq : topoCallOk = true := by decide +kernel

public section

variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {σ0 σs σ : RtState} {T n : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {off : Nat} {line : BitVec 64 × Nat}
  {m0 d : MachineData}

/-- **From `TOPOLOGY`'s test (215) to its slow path (1298)**, with its `Once` word `3`. -/
theorem cTopoU_step (hp : Placed code k) (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cTopoU (PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g
      st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cTopoV
      (PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hrs : cTopoU.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨⟨hB, σ, hr, hbuf⟩, h23⟩, h87⟩ := id hA.p
  refine At2.walk (cuts := [1298, 218]) (jt := jt) hp hA wTopoU ⟨trivial, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wTopoU_ok
  have hg : ∀ j < 88, gOf [] (cTopoU.envAt k g st.data) j = g j := fun _ _ => rfl
  have hw : writesWithin wTopoU.S0 dirtyF = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hP : PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0 (gOf [] (cTopoU.envAt k g st.data)) st1.data :=
    ⟨⟨⟨⟨hm.df.trans hB.1, hB.2⟩, σ, hr.walkCore h hS8 hA hrs hm (by decide) hw,
      hbuf.imp id fun hf => freshK_step hf hf.1 fun i hi => hm.kept_ro hA.wf _ (hf.2.2.1 i hi)⟩, h23⟩, h87⟩
  exact .done _ ⟨_, At2.next (B := cTopoV) (σ := []) (p := rD) (lim := dirtyF) (H' := fun _ _ => False)
    (P' := PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := cTopoV) (rest' := []) rfl hg h87 _ q hq)
    (boundsD_atCore h hA (B := cTopoV) rfl rfl rfl rfl h87 _)
    (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim)) hP⟩

/-- **A byte of a worker's `SCRATCH` cell** (`cell_byte`) from `BuildPreCore`. -/
theorem cell_byteCore {rt₀ : Runtime} (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {i : Nat}
    (hi : i < T) {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      (m0.dmem.get? q).isSome := by
  have hr : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
  obtain ⟨t1, -, -, t4, -⟩ := h.2.2.2.2.1.tls i hi
  exact ⟨(t4 q hq).1, fun hs ↦ h.frame.stackScratch hs hr, fun hf ↦ (h.frame.byte hf).2 hr,
    fun hf ↦ h.scratchPre q hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self))), hf⟩,
    BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq⟩

/-- **The workers' scratches along the fragment** (`Along.tls`) from `BuildPreCore`. -/
theorem Along.tlsCore {rt₀ : Runtime} (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) : TlsScratch σ T sc.tbs sc.off sc.lines d.dmem :=
        fun i hi ↦ by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.2.2.2.2.1.tls i hi
  have cb := fun {q} hq ↦ cell_byteCore h hi (q := q) hq
  have no : ∀ {q}, ¬ σ0.own q → (m0.dmem.get? q).isSome → ¬ σ.own q := fun h1 h2 ho ↦
      (hr.own _ ho).elim h1 fun hu ↦ unm_none hu h2
  refine ⟨scratchAt_of t1 (fun q hq ↦ hr.fixedAt ⟨(cb hq).1, (cb hq).2.1, (cb hq).2.2.1, (cb hq).2.2.2.1⟩
      (cb hq).2.2.2.2) fun j hj ↦ ?_,
    fun h0 ↦ hr.live _ (t2 h0), t3, fun q hq ↦ ⟨no (cb hq).1 (cb hq).2.2.2.2, (t4 q hq).2⟩,
        (congrFun hr.threads.1 i).trans t5,
    fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩
  · have h0 : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
    exact (hr.rt.2.1.2.2 _ (hr.live _ (t2 h0))).1 j hj
  · obtain ⟨u1, u2, u3⟩ := t6 q hq
    exact ⟨hr.kept q u2 u1, no u2 u1, u3⟩
  · have hm : (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := hq.elim (fun hq ↦ ⟨(cb hq).2.2.2.2, (cb hq).1⟩) fun hq ↦
        ⟨(t6 q hq).1, (t6 q hq).2.1⟩
    by_cases h0 : b ∈ σ0.live
    · exact t7 q hq b h0 hin
    · exact (hr.new b hb h0 q hin).elim hm.2 fun hu ↦ unm_none hu hm.1

/-- **`ColdAt` along the build's own code and the runtime's calls** (`ColdAt.along`), from `BuildPreCore`. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ColdAt.alongCore (h : ColdAt proveImage rt σ0 tb off line m0) (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hS : 8 ≤ S)
    (hp : BuildPreCore (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) : ColdAt proveImage rt σ tb off line d := by
  have key : ∀ q, InRegions (imageRegions proveImage tb) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ∀ b ∈ σ0.live,
      ¬ InRange b.1 b.2 q :=
    fun q ⟨r, hr, hq⟩ ↦ ⟨BarFix.mapped (h.image r hr).1 hq, (h.image r hr).2 q hq⟩
  refine h.later hl hr.rt hr.threads.1 (holeUnmapped_of h.hole hr.hole) (hr.tlsCore hp) (fun q hq ↦ ?_)
    fun q hq h1 _ ↦ ?_
  · obtain ⟨k1, k2, k3⟩ := key q hq
    exact ⟨hr.kept q k2 k1, fun ho ↦ (hr.own q ho).elim k2 fun hu ↦ unm_none hu k1, fun b hb hx ↦
      (em (b ∈ σ0.live)).elim (fun h0 ↦ k3 b h0 hx) fun h0 ↦ (hr.new b hb h0 q hx).elim k2 fun hu ↦ unm_none hu k1⟩
  · obtain ⟨k1, k2, -⟩ := key q hq
    have k4 := image_off_frame hi hS hp.rtPre.1.1 hq
    exact hr.fixed q k1 k2 k4.1 k4.2 h1

/-- **The setup's stack** at its call, one word below the frame (`setupStack_at`), from `BuildPreCore`. -/
theorem setupStack_atCore {m : MachineData} (hi : ImageOffFrame S tb m0)
    (hp : BuildPreCore (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hSi : Si + 8 ≤ S)
    (hown : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q) (hr : rspOf m = Fragment.fragBase m0) (hdf : m.df = false)
    (hmap : ∀ q, scratchRet m0 S q → (m.dmem.get? q).isSome) : SetupStack proveImage Si σ tb line m := by
  obtain ⟨hstk, -, -, hoff, -, hgot⟩ := hp.rtPre
  have sub : ∀ {q}, scratchRet m Si q → scratchRet m0 S q := fun hq ↦ Fragment.callee_scratchRet hstk hSi hr hq
  have h1 := hstk.1
  have h2 := hstk.2.1
  have e : (rspOf m).toNat = (rspOf m0).toNat - 8 := by
    rw [hr]
    unfold Fragment.fragBase
    bv_omega
  refine ⟨⟨by omega, by omega, fun i hi ↦ hmap _ (sub (ProverAsm.Runtime.inRange_add hi))⟩, fun q hq ↦
      ⟨fun ho ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩,
    fun l hl i hi hx ↦ hgot l hl i hi (sub hx), hdf, ?_⟩
  · exact (hown q ho).elim (hoff q (sub hq)) fun hu ↦ unm_none hu (BarFix.mapped hstk.2.2 (sub hq))
  · exact (image_off_frame hi (by omega) h1 hx).1 (sub hq)
  · exact hp.frame.2.2.2.2.2.2.1 q (sub hq) ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr Nat.one_pos,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · have := hp.2.1
    omega

/-- **`TOPOLOGY`'s setup on the slow path** (1298): to a stop of its contract (`Stp`), or back at 218 with
the setup's call `c` named: there the process has no pool (`ColdAt`) and the setup's stack (`SetupStack`), and the setup
returned with `TOPOLOGY` set (`TopoBack`); at 218 the memory and the callee-saved registers are the return's, RSP the
start's; the buffer as at the slow path. -/
theorem topo_call {Stp : MachineState → Prop} (hp : Placed code k) (hdf : Topo.TopologyInitDfIn Stp rt Si tb)
    (hSi : Si + 8 ≤ S) (h8 : 8 ≤ Si) (hl : ImageLink proveImage tb) (hi : ImageOffFrame S tb m0)
    (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreCore (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hU : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 cTopoV
      (PTopoU rt S σ0 k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ ∃ σ c m', Along rt S σ0
        (tb + addrOf inTaskDtpoffLabel) m0 σ st.data ∧
      ((g 26 = 0 ∧ g 22 = 8) ∨ FreshK σ0 σ m0 (g 22, 8 * (g 26).toNat) st.data) ∧
      AtSetupCall k 1301 (rspOf m0 - 16#64) keptRegs st.data c ∧ ColdAt proveImage rt σ tb off line c ∧
      SetupStack proveImage Si σ tb line c ∧ TopoBack rt Si σ c m' ∧ e.pc = Host.addrOf (k + 218) ∧
      rspOf e.data = rspOf m0 ∧ (∀ q, e.data.dmem.get? q = m'.dmem.get? q) ∧
      (∀ r ∈ keptRegs, reg e.data r = reg m' r) ∧ e.data.df = m'.df) st := by
  have hS8 : 8 ≤ S := by omega
  have hrs : cTopoV.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨⟨hB, σ, hr, hbuf⟩, -⟩, -⟩ := id hA.p
  have hstk := h.rtPre.1
  have h1 : S ≤ (rspOf m0).toNat := hstk.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hrsp : rspOf st.data = rspOf m0 := by
    refine (hA.m.regs .rsp (.ptr 0 8) rfl).trans ((eval_ptr (Fragment.region0 hA hrs st.data) 8).trans ?_)
    rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
    exact BitVec.add_zero _
  have e16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := Fragment.sub_toNat (n := 16) (by omega)
  have nw : NoWrap (rspOf m0 - 16#64) (2888 + 16) := by unfold NoWrap; rw [e16]; omega
  have eb : rspOf m0 - 16#64 + 16#64 = rspOf m0 := by bv_omega
  have e8 : rspOf m0 - 16#64 + 8#64 = Fragment.fragBase m0 := by unfold Fragment.fragBase; bv_omega
  -- the frame and the stack below it: data memory at the start and not the runtime's
  have firm : ∀ q, InRange (rspOf m0 - 16#64) (2888 + 16) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := fun q hq ↦ by
    rw [Sym.inRange_iff nw, e16] at hq
    by_cases hf : (rspOf m0).toNat ≤ q.toNat
    · have hx : Fragment.InFrag m0 2888 q := h.frame.inFrag_iff.2 (by omega)
      exact ⟨h.frame.isSome h.rtPre.1 hS8 hx, (h.frame.byte hx).1⟩
    · have hx : scratchRet m0 S q := by
        unfold scratchRet
        rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
        omega
      exact ⟨BarFix.mapped hstk.2.2 hx, h.rtPre.2.2.2.1 q hx⟩
  have hmap : Mapped st.data.dmem (rspOf m0 - 16#64) (2888 + 16) := fun i hi ↦
    hr.kept _ (firm _ (inRange_offset hi)).2 (firm _ (inRange_offset hi)).1
  have hco := hc.alongCore hl hi hS8 h hr
  have slot : ∀ {q}, InRange (rspOf m0 - 16#64) 16 q → scratchRet m0 S q := fun hx ↦
    Disp.site_frame (N := 8) h1 (by omega) (by omega) (inRange_le hx (by decide))
  -- `TOPOLOGY`'s `Once` word: `3` since the start
  have hl9 := lab_okCore (σ := σ0) h hS8 (q := (topologyLabel, 80, 20)) (by decide)
  have hTr : (addrOf topologyLabel, 24) ∈ imageRegions proveImage tb := Obj.region (setupObj_in setup_sub_prove topology_obj)
  have hUc : ∀ {m}, AtSetupCall k 1301 (rspOf m0 - 16#64) keptRegs st.data m →
      WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 := fun {m} hC ↦ hU.of_agree fun i hi4 ↦ by
    rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from
      ProverAsm.Runtime.add_ofNat_add _ 16 i]
    rw [hC.same _ fun hx ↦ (image_off_frame hi hS8 h1 ⟨_, hTr, inRange_offset (by omega)⟩).1 (slot hx)]
    exact hr.lab hl9 _ (show 16 + i < 20 by omega)
  have hok := topoCallOk_eq
  unfold topoCallOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv lv' hw hw'
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 hok
  -- the state at the call
  have call : ∀ {m}, AtSetupCall k 1301 (rspOf m0 - 16#64) keptRegs st.data m →
      ColdAt proveImage rt σ tb off line m ∧ SetupStack proveImage Si σ tb line m := fun {m} hC ↦ by
    have hrm : rspOf m = Fragment.fragBase m0 := hC.rsp.trans e8
    have hs : SetupStack proveImage Si σ tb line m :=
      setupStack_atCore hi h hSi hr.own hrm (hC.df.trans hB.1) fun q hq ↦
        hC.kept q (hr.kept q (h.rtPre.2.2.2.1 q hq) (BarFix.mapped hstk.2.2 hq))
    refine ⟨hco.same hl setup_sub_prove hC.kept (fun q hq ↦ hC.same q fun hx ↦ ?_) fun q hq ↦ ?_, hs⟩
    · have hsr : scratchRet m0 S q := slot hx
      rcases hq with ho | ⟨hq, -⟩ | ⟨l, hl', hq⟩
      · exact (hr.own q ho).elim (h.rtPre.2.2.2.1 q hsr) fun hu ↦ unm_none hu (BarFix.mapped hstk.2.2 hsr)
      · exact (image_off_frame hi hS8 h1 hq).1 hsr
      · obtain ⟨i, hi, rfl⟩ := InRange.offset hq
        exact h.rtPre.2.2.2.2.2 l hl' i hi hsr
    · rw [hC.same q fun hx ↦ ?_]
      · exact hco.hole q hq
      · have := (firm q (inRange_le hx (by decide))).1
        rw [Option.isNone_iff_eq_none.1 (hc.hole q hq)] at this
        cases this
  refine (cold_call (Stp := Stp) (Q := TopoBack rt Si σ) hp hw o1 hw' o2 (hdf σ)
    (fun m m' hq q hin hqm ↦ ?_) (by decide) nw (hA.pc) (hrsp.trans eb.symm) hmap fun m hC ↦ ?_).mono
    fun e he ↦ he.imp_right fun ⟨m, m', hC, hQ, hpc, hrsp', hmem, hregs, hdf'⟩ ↦
      ⟨σ, m, m', hr, hbuf, hC, (call hC).1, (call hC).2, hQ, hpc, hrsp'.trans eb, hmem, hregs, hdf'⟩
  · obtain ⟨σ', T, hpost, -⟩ := hq
    have hf := firm q hin
    exact hpost.1.2 q (fun hx ↦ hx.elim (fun ho ↦ (hr.own q ho).elim hf.2 fun hu ↦ unm_none hu hf.1) id) hqm
  · obtain ⟨hcc, hs⟩ := call hC
    have hU' := hUc hC
    have e := hcc.main
    subst e
    exact topologyPre_of_cold hcc hl hs setup_sub_prove (.inl hU')

end

#guard_axioms cTopoU_step
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ColdAt.alongCore
#guard_axioms topo_call
#guard_axioms cell_byteCore
#guard_axioms setupStack_atCore

end ProverAsm.Layout.X64.Build
