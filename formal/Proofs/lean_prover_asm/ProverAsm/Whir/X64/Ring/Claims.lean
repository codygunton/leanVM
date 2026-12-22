module

public import ProverAsm.Whir.X64.Ring.Start
public import ProverAsm.Whir.X64.Ring.Walks
public import ProverAsm.Whir.X64.Ring.Stops
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverX64V3Clmul.Runtime.Common
public meta import ProverAsm.Whir.X64.Ring.Walks

/-!
# The ring switch's claims phase, step by step

The fragment runs from `m0` (`RingPre`, `Ring.Start`) with the outer memory `OutR`: what code that dispatches
may write from `m0` but the start's regions (`ringRegions`). At `c0` the state is the start (`P0`); the walk
`w0` reaches `malloc`'s call for the states' buffer, and `malloc` returns at `cM` with `PM` (`c0_call`): the
runtime along the fragment, the block in RAX (ghost 26) null or handed out along the fragment, and the regions'
ghosts the start's (`BaseR`). From `cM` a null block ends at `handle_error`, a block is region 5 of `cN`
(`cM_step`).

The steps take the start's regions off the callees' footprint (`RegionsOff`, `Start.ring_off`) as a hypothesis.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Commit.X64.Keep (inRange_add)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the start's regions. -/
abbrev OutR (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData) :
    BitVec 64 → Prop :=
  OutF S σ0 pool wp T sc m0 (ringRegions m0)

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The ghosts of the regions after the frame are the start's: the GOT slots, the claim, the sponge. -/
def BaseR (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" ∧ g 20 = claimOf m0 ∧ g 28 = openRingLoc.ps m0

/-- The facts at `cM` and `cN`: the direction flag clear; the regions' ghosts the start's; the runtime along the
fragment at some `σ`; the states' buffer (ghost 26) null, or `1560` bytes handed out along the fragment and
aligned as `malloc`'s. -/
def PM (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ BaseR m0 g ∧ ∃ σ, RtF rt σ0 T sc m0 σ d ∧
    (g 26 = 0 ∨ (g 26 ≠ 0 ∧ FreshF σ0 σ m0 (g 26, 1560) d ∧ MallocAligned 1560 (g 26)))

/-- The facts from `cN` on: the direction flag clear; the regions' ghosts the start's; the runtime along the
fragment at some `σ`; the states' buffer (ghost 26) `1560` bytes handed out along the fragment, aligned as
`malloc`'s. -/
def PB (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ BaseR m0 g ∧ g 26 ≠ 0 ∧ MallocAligned 1560 (g 26) ∧ ∃ σ, RtF rt σ0 T sc m0 σ d ∧
    FreshF σ0 σ m0 (g 26, 1560) d

/-- The first five regions of the cuts, at ghosts the start's, are the start's (`ringRegions`). -/
theorem rs0_regions {m0 : MachineData} {g : Nat → BitVec 64} (h17 : g 17 = Fragment.fragBase m0)
    (hb : BaseR m0 g) : rs0.map (fun p => (g p.1, p.2)) = ringRegions m0 := by
  obtain ⟨h18, h19, h20, h28⟩ := hb
  simp only [rs0, List.map_cons, List.map_nil, h17, h18, h19, h20, h28]
  rfl

/-- Region `r < 5` of a cut whose regions begin with `rs0`, at ghosts the start's. -/
theorem region_lt5 {A : Cut2} {X : List (Nat × Nat)} (hrs : A.rs = rs0 ++ X) {m0 : MachineData}
    {g : Nat → BitVec 64} (h17 : g 17 = Fragment.fragBase m0) (hb : BaseR m0 g) {r : Nat} (hr : r < 5) :
    (A.regions g)[r]? = (ringRegions m0)[r]? := by
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [rs0]; omega), ← rs0_regions h17 hb,
    List.getElem?_map]

/-- The start's regions are not empty. -/
theorem ringRegions_pos {m0 : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (ringRegions m0)[r]? = some (b, n)) : 0 < n := by
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h => simp only [ringRegions, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h; omega
  | _ + 5, h => simp [ringRegions] at h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **`malloc`'s call from the start to `cM`**: from `c0`, through `w0` and `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack), the run reaches `cM` with `PM`. -/
theorem c0_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cM
      (PM rt σ0 T sc m0) g' st2) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hoff := ring_off h hS8 hA
  obtain ⟨hRt, -, hdf, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS⟩ := w0_malloc_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hb0 : (c0.envAt k (startG m0) m0).base 0 = fragBase m0 := base17 hA
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 : RtF rt σ0 T sc m0 σ0 st1.data := RtF.walk hF hstk hS8 hA rfl (rtF_start hRt) hm (by decide) hwr
  have hPc : RtPre rt Sr σ0 st1.data :=
    callee_rtPre hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 fun _ h => .inl h
  have hrdi : (reg st1.data .rdi).toNat = 1560 := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdiS]
    rfl
  have hreg : ∀ (r : Nat) (a : BitVec 64) (n : Nat), (c0.envAt k (startG m0) m0).regions[r]? = some (a, n) →
      ∀ i < n, InRegions (ringRegions m0) (a + BitVec.ofNat 64 i) := fun r a n hr i hi =>
    ⟨(a, n), List.mem_of_getElem? (by rw [c0_env_regions] at hr; exact hr),
      inRange_add a hi (by have := hA.wf.noWrap r a n hr; omega)⟩
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, hm.df.trans hdf⟩ rfl (σ := [])
    (res := [(.rax, 26)]) (resM := []) (p := 5) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  refine ⟨call_eff hoff hstk hSr hA hm hrsp (fun _ h => .inl h)
      (fun r a n hr i hi => callee_off hoff hstk hSr (fun _ h => .inl h) hrsp (hreg r a n hr i hi))
      (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
    fun q hq => by simp [cM] at hq,
    fun a ha => .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _) hcov
      (ha.resolve_right fun h => h)), hdf2, ?_, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_,
      fun b' hb' _ => ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact .inl h
    · exact .inr (unm_of_kept hk1 h)
    · exact h.elim
  · rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩
    · exact hl ▸ hb'
    · exact hl ▸ List.mem_cons_of_mem _ hb'
  · show reg st2.data .rax = 0 ∨ (reg st2.data .rax ≠ 0 ∧ FreshF σ0 σ1 m0 (reg st2.data .rax, 1560) st2.data ∧
      MallocAligned 1560 (reg st2.data .rax))
    rcases hal.2 with ⟨h0, -⟩ | ⟨h0, hH, hal', hl⟩
    · exact .inl h0
    · rw [hrdi] at hH hal' hl
      exact .inr ⟨h0, freshF_of_handed hRt.2.2.1 hk1 (fun _ h => .inl h) hH (hl ▸ List.mem_cons_self) (show 0 < 1560 by decide),
        hal'⟩


/-- **After `malloc` of the states' buffer** (`cM`): a null block ends at `handle_error`; a block is region 5 of
`cN`. -/
theorem cM_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringRegions m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cM (PM rt σ0 T sc m0) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cN
      (PB rt σ0 T sc m0) g' st') ∨ AtStop st') st := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  obtain ⟨hdf, hbase, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨hok, hcovB, hwr, hrsp0⟩ := wM_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wM ⟨trivial, trivial, trivial⟩ ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hh
    exact (stop_leaf hp hA rfl hm hrsp0 (by decide) hpc).mono fun _ h => .inr h
  obtain ⟨hm, hc, hpc⟩ := hh
  have h0 : g 26 ≠ 0 := fun h0 =>
    absurd ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 26) hc.1).mpr h0) (by decide)
  obtain ⟨-, hfresh, halign⟩ := hcase.resolve_left h0
  have hrt' := RtF.walk hF hRt.1 hS hA rfl hrt hm (by decide) hwr
  have hfresh' := hfresh.post hrt'.2.1 fun _ h => h
  refine .done _ (.inl ⟨_, hA.next (B := cN) hm hpc (σ := []) (p := 5) (lim := []) hok ?_
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcovB h)) (fun h => h.elim))
    ⟨hm.df.trans hdf, hbase, h0, halign, σ1, hrt', hfresh'⟩⟩)
  refine fresh2_new (B := cN) (p := 5) rfl (by decide) rfl hfresh'.2.2.1 hfresh'.2.2.2.1
    (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 5 := by
      have := regions_lt (B := cN.toCut) hb2
      simp only [show cN.toCut.rs = rsB from rfl, rsB, rs0, List.length_append, List.length_cons,
        List.length_nil] at this
      omega
    have hr : (ringRegions m0)[r2]? = some (b2, n2) := by
      rw [← region_lt5 (A := cN) rfl h17 hbase hr2]
      exact hb2
    have hcm : (cM.envAt k g st.data).regions[r2]? = some (b2, n2) := by
      rw [show (cM.envAt k g st.data).regions = cM.regions g from rfl,
        region_lt5 (A := cM) (X := []) rfl h17 hbase hr2]
      exact hr
    refine Fragment.apart_of_disjoint (by decide) (ringRegions_pos hr) hfresh.2.2.2.1
      (hA.wf.noWrap r2 b2 n2 hcm) fun p h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfresh.2.2.2.1 h1
    have ho := hoff _ ⟨(b2, n2), List.mem_of_getElem? hr, h2⟩
    rcases hfresh.2.2.2.2 i hi with hw | hw
    · exact ho.1 hw
    · unfold Unm at hw
      have := ho.2.1
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  · rcases hfresh.2.2.2.2 i hi with hw | hw
    · exact .inl (outF_own hoff hw)
    · exact .inr (Option.isNone_iff_eq_none.mp hw)


/-- **`__tls_get_addr`'s call** (`IN_TASK`'s address, through its PLT entry) from `cN` to `cT`, with `Sr + 8 ≤ S`
bytes of stack and `tlsIndex` the label of `IN_TASK`'s `tls_index`. -/
theorem cN_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringRegions m0)) {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cN (PB rt σ0 T sc m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cT
      (PB rt σ0 T sc m0) g' st2) st := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -, -, htm, htnw⟩ := h
  have hS8 : 8 ≤ S := by omega
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨hdf, hbase, h0, halign, σ1, hrt, hfresh⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS⟩ := wN_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wN ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [show (cN.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = tlsIndex := (hm.regs _ _ hrdiS).trans hidx
  have hspec : Spec (Kraken.Labels.label! "__tls_get_addr@PLT") _ _ :=
    ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ1
  refine Eventually.mono (At2.call hA hm hpc hspec ⟨hPc, by rw [hrdi]; exact fun i hi => hk1 _ (htm i hi),
    by rw [hrdi]; exact htnw, hm.df.trans hdf⟩ rfl (σ := []) (res := []) (resM := []) (p := 6) (lim := limT)
    (clim := []) (cp := []) (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hpost, hlive, _⟩, hdf2⟩
  have hkl : KeepsLive σ1 σ2 := fun b hb => hlive ▸ hb
  have hng : NoGift σ1 σ2 st1.data := fun a ha =>
    (hpost.2.2.2.2.1 a ha).elim .inl fun h => h.elim .inr False.elim
  refine ⟨call_eff hoff hstk hSr hA hm hrsp hrt1.2.2.2.1 (fun r a n hr i hi => ?_) (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cT] at hq,
    fun q hq => by simp [cT] at hq,
    fun a ha => .inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.resolve_right fun h => h)),
    hdf2, hbase, h0, halign, σ2, hrt1.post hk1 hpost hng hkl, hfresh.post hpost.2.2.1 hkl⟩
  have hr5 : r < 6 := by
    have := regions_lt (B := cN.toCut) hr
    simp only [show cN.toCut.rs = rsB from rfl, rsB, rs0, List.length_append, List.length_cons,
      List.length_nil] at this
    omega
  by_cases hr' : r < 5
  · have hrr : (ringRegions m0)[r]? = some (a, n) := by
      rw [← region_lt5 (A := cN) rfl h17 hbase hr']
      exact hr
    exact callee_off hoff hstk hSr hrt1.2.2.2.1 hrsp
      ⟨(a, n), List.mem_of_getElem? hrr, inRange_add a hi (by have := hA.wf.noWrap r a n hr; omega)⟩
  · obtain rfl : r = 5 := by omega
    have he : (a, n) = (g 26, 1560) := by
      have : (cN.envAt k g st.data).regions[5]? = some (g 26, 1560) := rfl
      rw [this] at hr
      exact (Option.some.inj hr).symm
    cases he
    exact hfresh.callee_off hrt1.2.1 hRt hSr hrsp hi

end

end

end ProverAsm.Whir.X64.Ring
