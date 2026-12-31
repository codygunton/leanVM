module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Contract.Prove.BuildCallsAt118
public import ProverAsm.Layout.X64.Build.S4.FillsInOrder
import ProverAsm.Heavy

/-!
# The six fills in their order from the build's start at 118, on one path (x86-64)

`fillCalls_run` gives from 118 the call of each table's fill with its return, for each of the six tables alone. **`fillsInOrder_run`** has them on one path: the call of table 0, its return, the
call of table 1, and so on to the return of table 5, or a stop. The steps are those of `WarmStart.fillCalls` and `coldCx_fillCalls`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone FillsOn FillsOn.anti FillsOn.map)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open scoped List

set_option Elab.async false

@[expose] public section

/-- The six fills in their order in a run with no pool at 118, each state reached from `s0`. -/
def Cx.FillsAll [Host] (c : Cx) (Sf : Nat) (s0 : MachineState) (L D : List MachineState) : Prop :=
  FillsOn L (fun t s ↦ (ColdCall c.Stp c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s ∨ WarmCall c.Stp c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s) ∧ Runs Host.exe s0 s)
    (fun t s r ↦ ColdDone c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s r ∨ WarmDone c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s r)
    (fun s ↦ c.Stp s ∧ Runs Host.exe s0 s) 6 0 D

/-- **The six fills in their order on the path `L`, after the states `D`**, from the build's start `m` at 118. With a pool there, or with one thread: each call and each return with a pool, or a
failed allocation. With no pool and two threads or more: each with no pool or with a pool that is set up, or a stop that a run from `m` reaches. -/
def FillsInOrderOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  FillsOn L (WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) (WarmDone rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) FailStop 6 0 D ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
    let rt' := holeRt rt m.dmem
    let Stp := ColdEndStopOf Ep rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
    FillsOn L (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
      (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
      Stp 6 0 D)

/-- **`FillsInOrderOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev FillsInOrder [Host] (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  FillsInOrderOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S Si k tb tlsOff a m L D

end

public section

variable [Host] {b s0 : MachineState} {C D : List MachineState}

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **From a start with a pool**: the six fills in their order, or a failed allocation. -/
theorem WarmStart.fillsInOrder_in {μ : ChainKind} (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) (hD : D <+ C ++ [⟨m, Host.addrOf (cd + 118)⟩]) :
    CanIn μ b C ⟨m, Host.addrOf (cd + 118)⟩ (fun L ↦ FillsOn L (WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a)
      (WarmDone rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a) FailStop 6 0 D) := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hf' : StopFacts (onFoot a m) := ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  have hst : StopOk FailStop (onFoot a m) := StopOk.failStop hf'
  have hτ : TausFit a.layout := by
    have h := F.admitted
    rw [F.layout] at h ⊢
    exact tausFit_of_layoutOf h
  have hmem : 0 < a.mem.len := by obtain ⟨κ, hκ⟩ := hf.memLen; rw [hκ]; exact Nat.two_pow_pos κ
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have h0 := B.pad
  have h1 := B.budget
  have h2 := B.claim
  have h3 := B.fillD
  obtain ⟨hnc, hpad, hfs⟩ := B.fillSpecs hfc
  refine .next (build_cut F.buildPre hf' hcode.main hcode.gPowers hcode.padTail hpA hcs B.pad B.malloc B.calloc B.realloc B.aligned B.free B.memset B.tls B.plt
    (F.offEq.symm ▸ B.drain) (by omega) (by omega)) fun s hx _ _ ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · refine .next (site_2009 (hs := hst) hcode.main hcode.run hcode.lanes hcode.linear F.buildPre hL (F.offEq.symm ▸ B.drain) h1 h2 (by omega) B.linear
      (F.tbs.symm ▸ B.lone) hA) fun e he _ _ ↦ ?_
    exact (S4.warm_order2009_in (Q := (g 94, g 95)) (Sr := Sr) (Sp := Sr + 512) (s0 := e) hcode.main F.buildPre hst (by omega) (by omega) B.free hnc (by omega) hpad hτ F.offEq (hfs.on _)
      F.placed F.tbs hL hmem (he.imp_right fun hy ↦ ⟨g, s, rfl, hy⟩) (.refl _)).mono fun _ _ hx ↦ FillsOn.map (fun _ _ h ↦ h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)
        (fun _ _ _ h ↦ h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩) (fun _ h ↦ h.1) (FillsOn.anti (hD.trans (List.sublist_append_left _ _)) hx)
  · exact .pure fun _ hL ↦ ⟨s, (hD.append (.refl _)).trans hL, .inl hx⟩

/-- `fillsInOrder_in` for some path (`Can`). -/
theorem WarmStart.fillsInOrder (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) (hD : D <+ C ++ [⟨m, Host.addrOf (cd + 118)⟩]) :
    Can b C ⟨m, Host.addrOf (cd + 118)⟩ (fun L ↦ FillsOn L (WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a)
      (WarmDone rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a) FailStop 6 0 D) :=
  WarmStart.fillsInOrder_in (μ := .path) F hL hspan B hcode hpA hfc hcs hD

end

section
variable {c : Cx} {Sr Ss Sd S2 Sm kt kj kR kL kLin kc km Sf Sp : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (I : c.Fills Sf Sp)
include E I

/-- **From 2009 with a pool.** -/
theorem Cx.Env.order2009_in {μ : ChainKind} {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {Q : BitVec 64 × BitVec 64} {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hx : At2009 none c.Stp Q c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : CanIn μ b C s (fun L ↦ c.FillsAll Sf s0 L D) := by
  obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
  obtain ⟨κ, hκ⟩ := E.memLen
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  exact (S4.warm_order2009_in E.code.main St.pre (E.stopOk i) E.sr I.sf E.free I.columns I.sp I.padding E.taus St.off (I.warm.on _) W.placed W.tbs hL
    (by show 0 < c.a.mem.len; rw [hκ]; exact Nat.two_pow_pos κ) hx hr).mono fun _ _ hx ↦ FillsOn.map (fun _ _ h ↦ ⟨.inr (h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩), h.2⟩)
      (fun _ _ _ h ↦ .inr (h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)) (fun _ h ↦ h) (FillsOn.anti hD hx)

/-- `order2009_in` for some path (`Can`). -/
theorem Cx.Env.order2009 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {Q : BitVec 64 × BitVec 64} {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hx : At2009 none c.Stp Q c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : Can b C s (fun L ↦ c.FillsAll Sf s0 L D) :=
  Cx.Env.order2009_in (μ := .path) E I St hL hx hD hr

/-- **From 1552 with a pool.** -/
theorem Cx.Env.order1552_in {μ : ChainKind} {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : CanIn μ b C s (fun L ↦ c.FillsAll Sf s0 L D) := by
  obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
  have hst : StopOk c.Stp a1 := by
    obtain ⟨i, rfl | rfl⟩ := St.args
    · exact E.stopOk i
    · exact absurd rfl hL
  obtain ⟨_, hA⟩ := hA
  refine .next (s3_run (Stp := c.Stp) E.code.main St.pre E.sr E.blockLanes hA) fun s2 h2 _ r2 ↦ ?_
  have hD1 := hD.trans (List.sublist_append_left C [s])
  rcases h2 with ⟨g, hA⟩ | h2
  · refine .next (site_2009 (hs := hst) E.code.main E.code.run E.code.lanes E.code.linear St.pre hL (St.off.symm ▸ E.drain) E.budget E.claim E.job E.linear
      (W.tbs.symm ▸ E.lone) hA) fun e he _ r3 ↦ ?_
    exact E.order2009_in I (Q := (g 94, g 95)) St hL (he.imp_right fun hy ↦ ⟨g, s2, rfl, hy⟩) (hD1.trans (List.sublist_append_left _ _)) ((hr.trans r2).trans r3)
  · exact .pure fun _ hL ↦ ⟨s2, (hD1.append (.refl _)).trans hL, .inl ⟨h2, hr.trans r2⟩⟩

/-- `order1552_in` for some path (`Can`). -/
theorem Cx.Env.order1552 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : Can b C s (fun L ↦ c.FillsAll Sf s0 L D) :=
  Cx.Env.order1552_in (μ := .path) E I St hL hA hD hr

/-- **From 118 with no pool the six fills in their order**, or a stop. -/
theorem Cx.Env.order_in {μ : ChainKind} (H : c.Head Sr Ss) (hD : D <+ C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩]) (hr : Runs Host.exe s0 ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    CanIn μ b C ⟨c.m0, Host.addrOf (c.cd + 118)⟩ (fun L ↦ c.FillsAll Sf s0 L D) := by
  have hcl := E.claim
  have hbu := E.budget
  have h8 := E.si8
  have hsi := E.si
  refine .next (E.first H) fun s hs _ r1 ↦ ?_
  replace r1 := hr.trans r1
  have hD1 := hD.trans (List.sublist_append_left _ [s])
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · refine .next (E.coldArm s hs) fun e he _ r2 ↦ ?_
    replace r2 := r1.trans r2
    have hD2 := hD1.trans (List.sublist_append_left _ [e])
    rcases he with he | he | he
    · exact .pure fun _ hL ↦ ⟨e, (hD1.append (.refl _)).trans hL, .inl ⟨he, r2⟩⟩
    · refine .next (E.run1856 he) fun e2 h2 _ r3 ↦ ?_
      replace r3 := r2.trans r3
      rcases h2 with h2 | ⟨-, -, ⟨g, hQ, J⟩ | ⟨_, _, _, _, _, _, _, _, g, s1, St, hL, hQ, J⟩⟩
      · exact .pure fun _ hL ↦ ⟨e2, (hD2.append (.refl _)).trans hL, .inl ⟨h2, r3⟩⟩
      · have C : S4.ColdIn c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a c.n c.pool c.wp0 c.line c.m0 :=
          ⟨E.start, E.cold, E.link, E.reads, E.threads⟩
        obtain ⟨κ, hκ⟩ := E.memLen
        exact (C.order2009_in E.code.main (E.stopOk _) I.sf E.taus E.sr E.free I.columns I.sp I.padding (by rw [hκ]; exact Nat.two_pow_pos κ) I.cold I.warm E.held
          (.inr ⟨g, e, hQ, J⟩) r3).mono fun _ _ hx ↦ FillsOn.anti hD2 hx
      · exact E.order2009_in I St hL (.inr ⟨g, s1, hQ, J⟩) hD2 r3
    · obtain ⟨hpc, hn2, g, d, σ, m, σ', p, wp', h0, hT, En⟩ := he
      obtain ⟨m1, N, W, K⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast E.start.buildPre) En hn2 (by omega) hsi
      exact .next (D2.d2_warm E.code.main E.code.padTail N rfl hT h0 hpc E.drain (by omega) E.drainS) fun s1 h1 _ r3 ↦
        E.order1552_in I ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
          ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
            fun _ ↦ W.line_live rfl, W, K⟩⟩ E.held h1 hD2 (r2.trans r3)
  · obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, -, -, -, hA⟩ := Cx.warm1038 E.held hs
    exact .next (D2.d2_run E.code.main E.code.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain) (by omega) E.drainS hA) fun s1 h1 _ r2 ↦
      E.order1552_in I St hL h1 hD1 (r1.trans r2)
  · exact .pure fun _ hL ↦ ⟨s, (hD.append (.refl _)).trans hL, .inl ⟨hs, r1⟩⟩

/-- `order_in` for some path (`Can`). -/
theorem Cx.Env.order (H : c.Head Sr Ss) (hD : D <+ C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩]) (hr : Runs Host.exe s0 ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    Can b C ⟨c.m0, Host.addrOf (c.cd + 118)⟩ (fun L ↦ c.FillsAll Sf s0 L D) :=
  Cx.Env.order_in (μ := .path) E I H hD hr

end

/-- **The six fills in their order on one path from the build's start at 118**, for every state of the pool and every count of threads there. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_ends_in {μ : ChainKind} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input}
    {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k)
    (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : Handoff.ProgramPowersAt σ m.dmem) (R : _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest S σ tb tlsOff a m) :
    CanIn μ b C ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ FillsInOrderOf Ep rt S Si k tb tlsOff a m L (C ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have h8 : 8 ≤ S := by have := B.si; omega
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · have W := F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image
    by_cases h2 : 2 ≤ T
    · refine (((coldCx_env_ends (hE hc.once) (Si := Si) W F.args.lanesHeld F.spanBound F.link (R.window.image_reads F hc.once ht h2) F.imageOffFrame hc hT B hcb K.fills hcs).order_in (coldCx_fills_ends (hE hc.once) B K.fills)
        (coldCx_head B F.dispatcher hka hcs) (.refl _) (.refl _))).mono fun L _ hx ↦ .inr ⟨hc.once, T, h2, ht, ?_⟩
      exact FillsOn.map (fun _ _ h ↦ h.1.imp (coldCall_untie h.2) (warmCall_untie h.2)) (fun _ _ _ h ↦ h) (fun _ h ↦ h.1.resolve_right fun hn ↦ hn h.2) hx
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact ((W.one F.link).fillsInOrder_in F.args.lanesHeld F.spanBound B hcb hka K.fills hcs (.refl _)).mono fun _ _ ↦ .inl
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    have W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m := F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image
    exact (W.fillsInOrder_in F.args.lanesHeld F.spanBound B hcb hka K.fills hcs (.refl _)).mono fun _ _ ↦ .inl

/-- `fillsInOrder_run_ends_in` for some path (`Can`). -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_ends {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input}
    {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k)
    (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : Handoff.ProgramPowersAt σ m.dmem) (R : _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest S σ tb tlsOff a m) :
    Can b C ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ FillsInOrderOf Ep rt S Si k tb tlsOff a m L (C ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_ends_in (μ := .path) hE K F B hpow R

/-- **The six fills in their order on one path from the build's start at 118**, for every state of the pool and every count of threads there. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_in {μ : ChainKind} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input}
    {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k)
    (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : Handoff.ProgramPowersAt σ m.dmem) (R : _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest S σ tb tlsOff a m) :
    CanIn μ b C ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ FillsInOrder rt S Si k tb tlsOff a m L (C ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_ends_in (fun _ _ ↦ (B.df.hole _).from) K F B hpow R

/-- `fillsInOrder_run_in` for some path (`Can`). -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.fillsInOrder_run {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input}
    {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k)
    (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : Handoff.ProgramPowersAt σ m.dmem) (R : _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest S σ tb tlsOff a m) :
    Can b C ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ FillsInOrder rt S Si k tb tlsOff a m L (C ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_in (μ := .path) K F B hpow R

end

#guard_axioms WarmStart.fillsInOrder
#guard_axioms WarmStart.fillsInOrder_in
#guard_axioms Cx.Env.order
#guard_axioms Cx.Env.order_in
#guard_axioms ProverAsm.Contract.Prove.Handoff.fillsInOrder_run
#guard_axioms ProverAsm.Contract.Prove.Handoff.fillsInOrder_run_in

end ProverAsm.Contract.Prove.EntryImage
