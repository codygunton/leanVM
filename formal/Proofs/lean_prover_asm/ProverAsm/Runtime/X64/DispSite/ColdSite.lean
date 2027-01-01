module

public import ProverX64V3Clmul.Runtime.DispKit.InitNamed
public import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Commit.X64.Keep.PubFlag

/-!
# The first dispatch of a process sets the pool up (x86-64)

A dispatch that finds `POOL` not set up calls `OnceLock<&Pool>::initialize` and goes back to the instruction after its
test.
**`cold_site_call`**: from the test, for any code and any frame, to the setup's call, to a stop inside it or its return, and to that
instruction, with the pool that the setup made. `cold_site`: the same with the call and the return forgotten.

- `PoolUpAt`: what a call of the setup gives, with `Pl` for what more a reader of the pool wants of its place, and `Gs`
for the stops inside it. `Layout/X64/Build/Disp/PoolPlace.lean` proves it;
- `SetupRun`, `SetupCall`, `SetupBack`, **`SetupNamed`**: a run in which one call of the setup is named, or none; others are not excluded. The named call, its return
and its pool are in one record;
- `SetUp.at_same`: `SetUp` at a later state with the same memory and the same callee-saved registers.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverX64V3Clmul.DispKit (AtSetupCall initOk jmpOk onceS init_step_callOf NamedCall)

set_option Elab.async false

@[expose] public section

/-- The registers that the test, the call and the jump back keep. -/
def keptRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- **The setup of `POOL`, at its entry**: in a process with no pool, with `T ≥ 2` threads detected, it returns with a
pool that is
ready, its place as `Pl` says (the runtime, the dispatcher's line, the threads, the pool, the workers' array, the
memory), or it stops in `Gs`. -/
def PoolUpAt [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop) : Prop :=
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ImageLink proveImage tb → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    (∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q) →
    Eventually (step1 Host.exe) (fun e =>
      (e.pc = retOf m ∧ rspOf e.data = rspOf m + 8#64 ∧ e.data.df = false ∧ ∃ σ' p wp,
        SetUp proveImage rt Si σ σ' tb off line T p wp m e.data ∧ Pl σ' line T p wp e.data.dmem) ∨
      Gs e)
      ⟨m, Kraken.label! poolInitLabel⟩

/-- **The data of one run of the setup**: the runtime `σ` and the dispatcher's `line` at its call, the runtime `σ'`, the pool `p` and the workers' array `wp` at its return. -/
structure SetupRun where
  σ : RtState
  line : BitVec 64 × Nat
  σ' : RtState
  p : BitVec 64
  wp : BitVec 64

/-- **`c` is the setup's entry**, in a process with no pool and `T` threads detected. -/
def SetupCall [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off T : Nat) (c : MachineState) : Prop :=
  c.pc = Kraken.label! poolInitLabel ∧ ∃ σ line, ColdAt proveImage rt σ tb off line c.data ∧ SetupStack proveImage Si σ tb line c.data ∧ TopologyAt T c.data.dmem

/-- **`e` is the return of the setup's call at `c`, with the pool that it made** (`g`). `Pl`: what more a reader wants of the pool's place. -/
def SetupBack [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off T : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (c e : MachineState) (g : SetupRun) : Prop :=
  c.pc = Kraken.label! poolInitLabel ∧ ColdAt proveImage rt g.σ tb off g.line c.data ∧ SetupStack proveImage Si g.σ tb g.line c.data ∧ e.pc = retOf c.data ∧ rspOf e.data = rspOf c.data + 8#64 ∧
    SetUp proveImage rt Si g.σ g.σ' tb off g.line T g.p g.wp c.data e.data ∧ Pl g.σ' g.line T g.p g.wp e.data.dmem

/-- **A run from `st` in which one call of the setup is named, or none**, to `X`: `X none` if none is named (this does not say that the run had none), else `X (some (c, e, g))` for the call `c`, its return `e` and its pool in `g`. `Gs`: the stops inside the setup. -/
abbrev SetupNamed [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off T : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop)
    (X : Option (MachineState × MachineState × SetupRun) → MachineState → Prop) (st : MachineState) : Prop :=
  NamedCall (SetupCall rt Si tb off T) Gs (SetupBack rt Si tb off T Pl) X st

/-- **The state after the setup**, `st` at the instruction after the test, from the state `d` at the test, RSP `F`. The
setup's call is entered at `m`: `d` but for the 16 bytes below `F`, which hold the return address. -/
structure ColdEnd [Kraken.Labels] (rt : Runtime) (Si : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (T : Nat) (F : BitVec 64)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (d m st : MachineData) (σ' :
        RtState)
    (p wp : BitVec 64) : Prop where
  rsp : rspOf st = F
  df : st.df = false
  regs : ∀ r ∈ keptRegs, reg st r = reg d r
  callRsp : rspOf m = F - 8#64
  callDf : m.df = d.df
  callRegs : ∀ r ∈ keptRegs, reg m r = reg d r
  callKept : Kept d.dmem m.dmem
  callSame : SameOutside d.dmem m.dmem (InRange (F - 16#64) 16)
  cold : ColdAt proveImage rt σ tb off line m
  stack : SetupStack proveImage Si σ tb line m
  up : SetUp proveImage rt Si σ σ' tb off line T p wp m st
  place : Pl σ' line T p wp st.dmem

end

public section

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp : BitVec 64} {line :
    BitVec 64 × Nat}
  {m m' m2 : MachineData}

/-- **`SetUp` at a later state** with the same memory and the same callee-saved registers. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.SetUp.at_same (su : SetUp I rt S σ σ' tb off line T p wp m m')
    (hd : m2.dmem = m'.dmem) (hr : ∀ r, calleeSaved r = true → m2.regs.get64 r = m'.regs.get64 r) :
    SetUp I rt S σ σ' tb off line T p wp m m2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, ⟨k1, k2, k3, k4, k5, k6⟩⟩ := su
  exact ⟨hd ▸ a1, hd ▸ a2, by rw [hd]; exact a3, a4, hd ▸ a5, hd ▸ a6, a7.of_same fun _ _ _ _ ↦
      by rw [hd], by rw [hd]; exact a8,
    hd ▸ a9, hd ▸ a10, hd ▸ a11, fun r hr' ↦ (hr r hr').trans (a12 r hr'),
    ⟨fun q h1 h2 h3 h4 ↦ by rw [hd]; exact k1 q h1 h2 h3 h4, fun q h1 h2 ↦ by rw [hd]; exact k2 q h1 h2, k3, k4, k5,
      fun q h1 h2 ↦ by rw [hd]; exact k6 q h1 h2⟩⟩

end

section
variable [Host] {rt : Runtime} {Si off : Nat} {tb : BitVec 64} {Gs : MachineState → Prop}

/-- **A dispatch that finds no pool, with the setup's call and return named** (`SetupNamed`): from its test of `POOL` at `s` to the setup's entry, to a stop inside it or to its return, and from there to `s'`, where the dispatch goes on. `hw` and `hw'` walk the code from the test to the call and from the call's
return `back` to `s'`. The frame has `N` bytes at `F`, none of them the runtime's. `hstk`: the call's stack is the site's to give. -/
theorem cold_site_callOf {code : List Directive} {k : Nat} {jt : List (Nat × Nat)}
    {cuts cuts' : List Nat} {s back s' N : Nat} (hp : NativeRustcX64.Sym.WalkFrom code k jt cuts s) (hp' : NativeRustcX64.Sym.WalkFrom code k jt cuts' back) {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS (N + 16)) = some lv) (hok : initOk poolInitLabel keptRegs back lv = true)
    (hw' : run code jt cuts' back (ProverX64V3Clmul.DispKit.callS (N + 16)) = some lv') (hok' : jmpOk s' keptRegs lv'
        = true)
    {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} (hup : PoolUpAt rt Si tb off Pl Gs)
    {T : Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (hl : ImageLink proveImage tb) {σ : RtState} {line : BitVec 64 × Nat}
    {F : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = F)
    (hdf : st.data.df = false) (hc : ColdAt proveImage rt σ tb off line st.data) (ht : TopologyAt T st.data.dmem)
    (hmap : Mapped st.data.dmem (F - 16#64) (N + 16)) (hnw : NoWrap (F - 16#64) (N + 16))
    (hown : ∀ q, InRange (F - 16#64) (N + 16) q → ¬ σ.own q)
    (hap : Apart (F - 16#64) (N + 16) (addrOf poolLabel) 12) (hN : 0 < N) (hSi : 8 ≤ Si)
    (hstk : ∀ m, rspOf m = F - 8#64 → m.df = false → Kept st.data.dmem m.dmem → SetupStack proveImage Si σ tb line m)
    (hlive : ∀ b ∈ gPowBlocks st.data.dmem, b ∈ σ.live)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks st.data.dmem) q) :
    SetupNamed rt Si tb off T Pl Gs (fun o e ↦ ∃ (c b : MachineState) (σ' : RtState) (p wp : BitVec 64), o = some (c, b, ⟨σ, line, σ', p, wp⟩) ∧ e.pc = Host.addrOf (k + s') ∧ e.data.dmem = b.data.dmem ∧
      ColdEnd rt Si σ tb off line T F Pl st.data c.data e.data σ' p wp) st := by
  have e8 : F - 16#64 + 8#64 = F - 8#64 := by bv_omega
  have e16 : F - 16#64 + 16#64 = F := by bv_omega
  have low : ∀ {q}, InRange (F - 16#64) 16 q → InRange (F - 16#64) (N + 16) q := fun hq ↦
      Nat.lt_of_lt_of_le hq (Nat.le_add_left _ _)
  have hPr : (addrOf poolLabel, 16) ∈ imageRegions proveImage tb :=
    Obj.region (setupObj_in setup_sub_prove (o := .static (poolLabel, 16)) (by decide +kernel))
  have hPn : NoWrap (addrOf poolLabel) 16 := hl.noWrap hPr
  -- the state at the call
  have call : ∀ {m}, AtSetupCall k back (F - 16#64) keptRegs st.data m → rspOf m = F - 8#64 ∧ m.df = false ∧
      SetupStack proveImage Si σ tb line m ∧ ColdAt proveImage rt σ tb off line m ∧ TopologyAt T m.dmem ∧
      gPowBlocks m.dmem = gPowBlocks st.data.dmem := fun {m} hA ↦ by
    have hr : rspOf m = F - 8#64 := hA.rsp.trans e8
    have hd : m.df = false := hA.df.trans hdf
    have hs := hstk m hr hd hA.kept
    have h1 := hs.stack.1
    have h2 := hs.stack.2.1
    rw [hr] at h1 h2
    have e0 : (F - 16#64).toNat + 16 = F.toNat := by
      have h := congrArg BitVec.toNat e16
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
      unfold NoWrap at hnw
      omega
    have e1 : (F - 8#64).toNat = F.toNat - 8 := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have e2 : (F - 8#64 - BitVec.ofNat 64 Si).toNat = F.toNat - 8 - Si := by
      rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat]; omega
    have on : ∀ {q}, InRange (F - 16#64) 16 q → scratchRet m Si q := fun {q} hq ↦ by
      unfold scratchRet
      rw [hr, Sym.inRange_iff (by omega), e2]
      rw [Sym.inRange_iff (by omega)] at hq
      omega
    have hag : ∀ q, ¬ InRange (F - 16#64) 16 q → m.dmem.get? q = st.data.dmem.get? q := hA.same
    have hso : ∀ l : Obj, l.In proveImage → ∀ q,
        InRange (l.at tb).1 (l.at tb).2 q → m.dmem.get? q = st.data.dmem.get? q := fun l hm q hq ↦
      hag q fun hx ↦ (hs.off q (on hx)).2.1 ⟨_, Obj.region hm, hq⟩
    refine ⟨hr, hd, hs, ?_, ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦
      hso (.static (topologyLabel, 24)) (setupObj_in setup_sub_prove (by decide +kernel)) _
      (Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add hi : InRange _ topoBytes _) (show topoBytes ≤ 24 by
          decide)), ?_⟩
    · refine hc.same hl setup_sub_prove hA.kept (fun q hq ↦ hag q fun hx ↦ ?_) fun q hq ↦ ?_
      · obtain ⟨o1, o2, -⟩ := hs.off q (on hx)
        rcases hq with hq | hq | ⟨l, hl', hq⟩
        · exact o1 hq
        · exact o2 hq.1
        · have e : gotAddr l + BitVec.ofNat 64 (q - gotAddr l).toNat = q := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact hs.got l hl' _ hq (by rw [e]; exact on hx)
      · have hn := Option.isNone_iff_eq_none.1 (hc.hole q hq)
        rw [hag q fun hx ↦ ?_, hn]
        · rfl
        · obtain ⟨i, hi, rfl⟩ := InRange.offset (low hx)
          have := hmap i hi
          rw [hn] at this
          cases this
    · exact gPowBlocks_same fun i hi ↦ hso (.static (ProverAsm.Statement.Build.X64.gPowTablesLabel, 56))
        (proveImage_statics.statics _ (by decide +kernel)) _
        (ProverAsm.Runtime.inRange_add hi)
  refine (init_step_callOf (Stp := Gs)
    (P := fun m ↦ AtSetupCall k back (F - 16#64) keptRegs st.data m)
    (Q := fun m m' ↦ m'.df = false ∧ ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m m' ∧
        Pl σ' line T p wp m'.dmem)
    hp hp' hw hok hw' hok' (fun m hA ↦ ?_) (fun m m' hq q hin hqm ↦
        ?_) (Nat.le_add_left _ _) hnw hpc (hrsp.trans e16.symm) hmap
    (by unfold NoWrap at hPn ⊢; omega) (fun i hi ↦
        (hc.image _ hPr).1 i (by show i < 16; omega)) hap hc.once fun _ hA ↦ hA).map
    (fun _ ⟨_, _, h, _⟩ ↦ nomatch h) (fun c h ↦ ?_) fun c b _ hB ↦ ?_
  · obtain ⟨-, -, hs, c1, c2, c3⟩ := call hA
    refine (hup σ line T m h2 hT hl c1 hs c2 (by rw [c3]; exact hlive) (by rw [c3]; exact hline)).mono fun e he ↦ ?_
    exact he.imp (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩) id
  · obtain ⟨-, σ', p, wp, su, -⟩ := hq
    exact su.kept.kept q hqm (hown q hin)
  · obtain ⟨h1, hA⟩ := h
    obtain ⟨-, -, c3, c4, c5, -⟩ := call hA
    exact ⟨h1, σ, line, c4, c3, c5⟩
  · obtain ⟨h1, hA, b1, b2, hd', σ', p, wp, su, pl⟩ := hB
    obtain ⟨c1, c2, c3, c4, -, -⟩ := call hA
    refine ⟨⟨σ, line, σ', p, wp⟩, ⟨h1, c4, c3, b1, b2, su, pl⟩, fun e ⟨_, _, h, hpc2, hrsp2, hmem2, hregs2, hdf2⟩ ↦ ?_⟩
    cases h
    have em : e.data.dmem = b.data.dmem := ProverAsm.Commit.X64.Keep.dmem_ext hmem2
    have cs : ∀ r, calleeSaved r = true → r ∈ keptRegs := fun r hr' ↦ by
      cases r <;> first | exact absurd hr' (by decide) | simp [keptRegs]
    have su2 := su.at_same em fun r hr' ↦ hregs2 r (cs r hr')
    refine ⟨c, b, σ', p, wp, rfl, hpc2, em, ⟨hrsp2.trans e16, hdf2.trans hd', fun r hr' ↦ ?_, c1, hA.df, hA.regs, hA.kept, hA.same, c4, c3, su2, by rw [em]; exact pl⟩⟩
    have hsv : ∀ r ∈ keptRegs, calleeSaved r = true := by decide
    exact (su2.saved r (hsv r hr')).trans (hA.regs r hr')

/-- `cold_site_callOf` where the function is placed. -/
theorem cold_site_call {code : List Directive} {k : Nat} (hp : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)}
    {cuts cuts' : List Nat} {s back s' N : Nat} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS (N + 16)) = some lv) (hok : initOk poolInitLabel keptRegs back lv = true)
    (hw' : run code jt cuts' back (ProverX64V3Clmul.DispKit.callS (N + 16)) = some lv') (hok' : jmpOk s' keptRegs lv'
        = true)
    {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} (hup : PoolUpAt rt Si tb off Pl Gs)
    {T : Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (hl : ImageLink proveImage tb) {σ : RtState} {line : BitVec 64 × Nat}
    {F : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = F)
    (hdf : st.data.df = false) (hc : ColdAt proveImage rt σ tb off line st.data) (ht : TopologyAt T st.data.dmem)
    (hmap : Mapped st.data.dmem (F - 16#64) (N + 16)) (hnw : NoWrap (F - 16#64) (N + 16))
    (hown : ∀ q, InRange (F - 16#64) (N + 16) q → ¬ σ.own q)
    (hap : Apart (F - 16#64) (N + 16) (addrOf poolLabel) 12) (hN : 0 < N) (hSi : 8 ≤ Si)
    (hstk : ∀ m, rspOf m = F - 8#64 → m.df = false → Kept st.data.dmem m.dmem → SetupStack proveImage Si σ tb line m)
    (hlive : ∀ b ∈ gPowBlocks st.data.dmem, b ∈ σ.live)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks st.data.dmem) q) :
    SetupNamed rt Si tb off T Pl Gs (fun o e ↦ ∃ (c b : MachineState) (σ' : RtState) (p wp : BitVec 64), o = some (c, b, ⟨σ, line, σ', p, wp⟩) ∧ e.pc = Host.addrOf (k + s') ∧ e.data.dmem = b.data.dmem ∧
      ColdEnd rt Si σ tb off line T F Pl st.data c.data e.data σ' p wp) st :=
  cold_site_callOf (hp.walkFrom s) (hp.walkFrom back) hw hok hw' hok' hup h2 hT hl hpc hrsp hdf hc ht hmap hnw hown hap hN hSi hstk hlive hline

/-- **A dispatch that finds no pool**, from its test of `POOL` at `s`: to a stop inside the setup, or, with the pool
that the setup
made, to `s'`, where the dispatch goes on. `hw` and `hw'` walk the code from the test to the call and from the call's
return `back` to `s'`. The frame has `N` bytes at `F`,
none of them the runtime's. `hstk`: the call's stack is the site's to give. -/
theorem cold_site {code : List Directive} {k : Nat} (hp : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)}
    {cuts cuts' : List Nat} {s back s' N : Nat} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS (N + 16)) = some lv) (hok : initOk poolInitLabel keptRegs back lv = true)
    (hw' : run code jt cuts' back (ProverX64V3Clmul.DispKit.callS (N + 16)) = some lv') (hok' : jmpOk s' keptRegs lv'
        = true)
    {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} (hup : PoolUpAt rt Si tb off Pl Gs)
    {T : Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (hl : ImageLink proveImage tb) {σ : RtState} {line : BitVec 64 × Nat}
    {F : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = F)
    (hdf : st.data.df = false) (hc : ColdAt proveImage rt σ tb off line st.data) (ht : TopologyAt T st.data.dmem)
    (hmap : Mapped st.data.dmem (F - 16#64) (N + 16)) (hnw : NoWrap (F - 16#64) (N + 16))
    (hown : ∀ q, InRange (F - 16#64) (N + 16) q → ¬ σ.own q)
    (hap : Apart (F - 16#64) (N + 16) (addrOf poolLabel) 12) (hN : 0 < N) (hSi : 8 ≤ Si)
    (hstk : ∀ m, rspOf m = F - 8#64 → m.df = false → Kept st.data.dmem m.dmem → SetupStack proveImage Si σ tb line m)
    (hlive : ∀ b ∈ gPowBlocks st.data.dmem, b ∈ σ.live)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks st.data.dmem) q) :
    Eventually (step1 Host.exe) (fun e ↦ Gs e ∨ (e.pc = Host.addrOf (k + s') ∧
      ∃ m σ' p wp, ColdEnd rt Si σ tb off line T F Pl st.data m e.data σ' p wp)) st :=
  (cold_site_call hp hw hok hw' hok' hup h2 hT hl hpc hrsp hdf hc ht hmap hnw hown hap hN hSi hstk hlive hline).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
    fun _ _ _ _ _ ⟨_, _, σ', p, wp, _, h1, _, h2⟩ ↦ .inr ⟨h1, _, σ', p, wp, h2⟩

end

end

#guard_axioms cold_site_call
#guard_axioms cold_site

end ProverAsm.Runtime.X64.DispSite
