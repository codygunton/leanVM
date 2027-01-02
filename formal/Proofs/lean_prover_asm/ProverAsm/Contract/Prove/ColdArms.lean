module

public import ProverAsm.Contract.Prove.ColdMovedEnd
public import ProverAsm.Layout.X64.Build.D3.First
import ProverAsm.Heavy

/-!
# The arms of the join up to 2009

The build with no pool at its start, from 1038 on (`ColdJoin.lean`):

- `Cx.movedArm`: 1038 to 2656 with the pool that D1 set up;
- `Cx.coldArm`: 1038 to 1856 with no pool, or to 1069 where D2 has set the pool up;
- `Cx.arm1069`: 1069 to 2656 with the pool that D2 set up;
- `Cx.run1856`: 1856 to 2009, with no pool or with the one that D3 set up, the steps' lanes written.

`Cx.Env`: what the arms take: the start, the placed code, the contracts of the callees and their stacks.

`Cx.EnvP`: the same for stops that need not have every failed allocation, only those of the callees' contracts.

`Cx.EnvBut`: the same at a host where `prove_execution` is placed but for the directive at the end of a stretch. `Cx.EnvP.front` is the stretch to 1856, `Cx.EnvOf.to2009` the one from there to 2009. So each can be taken where its end is the first arrival at it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime.X64.DispSite (PoolUpAt SetupNamed SetupRun)
open ProverX64V3Clmul.DispKit (NamedCall Runs eventually_runsBy)
open ProverAsm.Witness.X64.Tramp.Run (runCalls runCalls_fail)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **What the arms take, but for the fills**, with no say on which failed allocations are stops; `K`: the placed code. The stacks: the setup `c.Si`, the C library `Sr`, a claim `Sd` with `S2` for its calls, the
memory's copies `Sm`. -/
structure Cx.EnvP [Host] (c : Cx) (K : Prop) (Sr Sd S2 Sm : Nat) : Prop where
  code : K
  start : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0
  link : ImageLink proveImage c.tb
  reads : RegionsApart (imageList c.tb) (buildReads proveBuildLoc c.m0)
  offFrame : ImageOffFrame c.S c.tb c.m0
  cold : ColdAt proveImage c.rt c.σ0 c.tb c.off c.line c.m0
  up : PoolUpAt c.rt c.Si c.tb c.off (Disp.PlAt c.tb c.off) c.Stp
  held : c.a.LanesHeld
  threads : c.n < 2 ^ 64
  memLen : ∃ κ, c.a.mem.len = 2 ^ κ
  taus : TausFit c.a.layout
  panicOk : ∀ i, PanicOk c.Stp { c.a with inputs := i }
  si8 : 8 ≤ c.Si
  si : c.Si + 8 ≤ c.S
  sr : Sr + 8 ≤ c.S
  sm : Sm + 488 ≤ c.S
  budget : c.rt.budget ≤ S2
  claim : S2 + 2728 ≤ Sd
  job : Sd + 768 ≤ c.S
  drainS : Sd + drainFrame + 8 ≤ c.S
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  memset : MemsetSpec c.rt Sr
  memcpy : MemcpySpec c.rt Sr
  memcpyM : MemcpySpec c.rt Sm
  free : FreeSpec c.rt Sr
  blockLanes : BlockLanesS c.Stp c.rt Sr
  drain : DrainSpecMachine c.rt Sd c.cell c.off
  lone : LoneLib c.rt c.tb

/-- **What the arms take, but for the fills**, where each failed allocation is a stop. -/
structure Cx.EnvOf [Host] (c : Cx) (K : Prop) (Sr Sd S2 Sm : Nat) : Prop extends c.EnvP K Sr Sd S2 Sm where
  fail : ∀ e, FailStop e → c.Stp e

/-- **What the arms take, at a host where `prove_execution` is placed but for its directive `e`**: for the arms of the stretch that ends at `e`. -/
abbrev Cx.EnvBut [Host] (c : Cx) (e Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat) : Prop := c.EnvOf (BuildCodeBut e c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm

/-- **What the arms take.** -/
structure Cx.Env [Host] (c : Cx) (Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat) : Prop extends c.EnvOf (BuildCode c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm where
  fills : ∀ T p wp sc, sc.off = c.off → FillsRun c.Stp c.rt c.S c.cd T p wp c.cell c.tb sc

/-- **2009 with the pool of the setup's call `r`** (`Cx.Warm2009`). -/
def Cx.Warm2009By [Host] (c : Cx) (r : SetupRun) (s st : MachineState) : Prop :=
  ∃ rt₀ σ1 T sc a1 m1 g s1, c.Started rt₀ σ1 T r.p r.wp sc a1 m1 ∧ a1.LanesHeld ∧ (g 94, g 95) = stackQ s.data ∧ JoinedAt none c.rt c.S σ1 T r.p r.wp c.cell sc a1 c.cd c.tb m1 g s1 st

end

public section

/-- The stops, for the arguments on any footprint. -/
theorem Cx.EnvOf.stopOk [Host] {c : Cx} {K : Prop} {Sr Sd S2 Sm : Nat} (E : c.EnvOf K Sr Sd S2 Sm) (i : BitVec 64 → Prop) : StopOk c.Stp { c.a with inputs := i } := ⟨E.fail, (E.panicOk i).panic⟩

theorem Cx.Warm2009By.warm [Host] {c : Cx} {r : SetupRun} {s st : MachineState} (h : c.Warm2009By r s st) : c.Warm2009 s st :=
  let ⟨rt₀, σ1, T, sc, a1, m1, g, s1, h⟩ := h; ⟨rt₀, σ1, T, _, _, sc, a1, m1, g, s1, h⟩

/-! ## The stretch to 1856, where the directive there may be another one -/

section
variable [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat} (E : c.EnvP (BuildCodeBut 1856 c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm)
include E

/-- **1552 to 1856 from a start with a pool.** -/
theorem Cx.EnvP.run1552 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld) (ht : sc.tbs 0 = c.tb)
    (hP : PoolPlaced σ1 T p wp c.cell sc m1.dmem) (hpl : 2 ≤ T → PoolPlaces σ1 T p wp c.cell sc m1.dmem)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) : Eventually (step1 Host.exe) (fun s ↦ c.Warm1856 s ∨ c.Stp s) s := by
  obtain ⟨i, e | e⟩ := id St.args
  swap
  · subst e; exact absurd rfl hL
  have : PanicOk c.Stp a1 := e ▸ E.panicOk i
  obtain ⟨_, hA⟩ := hA
  exact (s3_run (Stp := c.Stp) E.code.main St.pre E.sr E.blockLanes hA).mono fun _ h ↦
    h.imp_left fun ⟨g, h⟩ ↦ ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, ht, hP, hpl, h⟩

/-- **From 1038 with the pool that D1 set up.** -/
theorem Cx.EnvP.run1038 {s : MachineState} (hs : c.Warm1038 s) : Eventually (step1 Host.exe) (fun s ↦ c.Warm1856 s ∨ c.Stp s) s := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, ht, hP, hpl, hA⟩ := hs
  have hcl := E.claim
  have hbu := E.budget
  exact (D2.d2_run E.code.main E.code.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain)
      (by omega) E.drainS hA).bind fun s1 h1 ↦ E.run1552 St hL ht hP hpl h1

/-- **From 1038 with no pool, with the setup's call and return named**: to 1856 and no call of the setup is named, or to 1069 with the pool of the call `r`, or to a stop. -/
theorem Cx.EnvP.coldArm_call {s : MachineState} (hs : c.Cold1038 s) : SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp (fun o e ↦ c.Stp e ∨ o = none ∧ c.Cold1856 e ∨
    ∃ s b r, o = some (s, b, r) ∧ D2.Cold2By c.rt c.Si c.S c.σ0 c.n c.pool c.wp0 c.cell c.tb c.off c.line c.a0 c.cd c.m0 s.data r e) s := by
  obtain ⟨g, hA⟩ := hs
  have : PanicOk c.Stp (onFoot c.a c.m0) := E.panicOk (argFoot c.a c.m0)
  have h := E.start.buildPre
  refine (D2.d2_cold_call E.code.main E.up E.link E.offFrame E.cold h E.threads E.si8 E.si E.sr E.memset hA).bind (fun s1 h1 ↦ ?_) fun oc e h1 ↦ ?_
  · rcases h1 with ⟨-, _, h1⟩ | ⟨_, _, _, h1, _⟩
    · exact .none ((s3_run (Stp := c.Stp) E.code.main h E.sr E.blockLanes h1).mono fun s2 h2 ↦ h2.elim (fun h2 ↦ .inr (.inl ⟨rfl, h2⟩)) .inl)
    · cases h1
  · exact .done _ (.inr (.inr (h1.resolve_left fun h ↦ nomatch h.1)))

/-- **From 1038 with no pool** to 1856, or to 1069 where D2 has set the pool up, or to a stop. -/
theorem Cx.EnvP.coldArm : c.ColdArm := fun _ hs ↦
  (E.coldArm_call hs).eventually (fun _ h ↦ h.imp_right (·.elim (fun h ↦ .inl h.2) fun ⟨_, _, _, h, _⟩ ↦ nomatch h)) (fun _ ↦ .inl)
    fun _ _ _ _ _ h ↦ h.imp_right (·.elim (fun h ↦ nomatch h.1) fun ⟨_, _, _, _, h⟩ ↦ .inr h.cold2)

/-- **From 1069 with the pool that D2 set up.** -/
theorem Cx.EnvP.run1069 {e : MachineState} (he : D2.Cold2 c.rt c.Si c.S c.σ0 c.n c.pool c.wp0 c.cell c.tb c.off c.line c.a0 c.cd c.m0 e) : Eventually (step1 Host.exe) (fun s ↦ c.Warm1856 s ∨ c.Stp s) e := by
  obtain ⟨hpc, hn, g, d, σ, m, σ', p, wp', h0, hT, En⟩ := he
  have h := E.start.buildPre
  have h8 := E.si8
  have hsi := E.si
  have hcl := E.claim
  have hbu := E.budget
  obtain ⟨m1, N, W, K⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast h) En hn (by omega)
      hsi
  exact (D2.d2_warm E.code.main E.code.padTail N rfl hT h0 hpc E.drain (by omega) E.drainS).bind fun s1 h1 ↦
    E.run1552 ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
        ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
          fun _ ↦ W.line_live rfl, W, K⟩⟩ E.held W.tbs W.placed W.places h1

/-- **118 to 1856 with no pool at 118**, from the run to 1038 (`cold_1038`): with no pool there, or with the one that D1 or D2 set up, or a stop. -/
theorem Cx.EnvP.front (h0 : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    Eventually (step1 Host.exe) (fun s ↦ (c.Cold1856 s ∨ c.Warm1856 s) ∨ c.Stp s) ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have warm : ∀ {s}, Eventually (step1 Host.exe) (fun s ↦ c.Warm1856 s ∨ c.Stp s) s → Eventually (step1 Host.exe) (fun s ↦ (c.Cold1856 s ∨ c.Warm1856 s) ∨ c.Stp s) s :=
    fun h ↦ h.mono fun _ h ↦ h.imp_left .inr
  refine h0.bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · refine (E.coldArm s hs).bind fun e he ↦ ?_
    rcases he with he | he | he
    · exact .done _ (.inr he)
    · exact .done _ (.inl (.inl he))
    · exact warm (E.run1069 he)
  · exact warm (E.run1038 (Cx.warm1038 E.held hs))
  · exact .done _ (.inr hs)

end

/-! ## The stretch to 2009, where the directive after it may be another one -/

section
variable [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat} (E : c.EnvP (BuildCodeBut 2010 c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm)
include E

/-- **From 1856 with no pool to 2009, with the setup's call and return named**: the steps' lanes written, and no call of the setup is named, or with the pool of the call `r`; or the stop of a claim after one of its `calloc`s failed. -/
theorem Cx.EnvP.run1856_null {s : MachineState} (hs : c.Cold1856 s) :
    SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp (fun o e ↦ ClaimNull (runCalls kR) e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧
      (o = none ∧ c.Cold2009 s e ∨ ∃ s' b r, o = some (s', b, r) ∧ c.Warm2009By r s e)) s := by
  obtain ⟨g, hA⟩ := hs
  have h := E.start.buildPre
  have h8 := E.si8
  have hsi := E.si
  have hQ := cut_stack hA
  have hW : StackWin (onFoot c.a c.m0) s.data := cut_window hA
  have hmem : 0 < c.a.mem.len := by obtain ⟨κ, hκ⟩ := E.memLen; rw [hκ]; exact Nat.two_pow_pos κ
  refine (D3.d3_cold_call E.code.main E.code.run E.code.lanes E.code.linear E.up E.link E.offFrame E.cold h E.held E.threads
      h8 hsi E.budget
    E.claim E.job E.linear E.drain E.lone hA).bind (fun e he ↦ ?_) fun oc e he ↦ ?_
  · rcases he with he | ⟨-, L, σ, σ1, l1, F, En⟩ | ⟨_, _, _, h, _⟩
    · exact .none (.done _ (.inl he))
    · have J : JoinedAt (some c.n) c.rt c.S c.σ0 1 c.pool c.wp0 c.cell c.sc0 c.a0 c.cd c.tb c.m0 g s e :=
        ⟨L, σ, σ1, l1, F.1, F.2.1, F.2.2.1, F.2.2.2, En⟩
      exact .none (.done _ ((lanes_at (Stp := ClaimNull (runCalls kR)) h E.held (by omega) hmem hW (.inr ⟨g, s, hQ, J⟩)).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h2, .inl ⟨rfl, g, hQ, J⟩⟩))
    · cases h
  · rcases he with he | ⟨h, -⟩ | ⟨s', b, r, ho, hpc, d, L, F, hT, En⟩
    · exact .done _ (.inl he)
    · cases h
    cases ho
    obtain ⟨-, hn, perf, eff, hTT, H, P, -⟩ := hT
    obtain ⟨m1, N, W, K⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (P.toPast h) En hn (by omega) hsi
    refine (D3.d3_warm E.code.main E.code.run E.code.lanes E.code.linear N rfl h E.held F hTT H hpc E.drain E.budget
        E.claim E.job
      E.linear).mono fun st hx ↦ ?_
    rcases hx with hx | ⟨s1, J⟩
    · exact .inl hx
    exact (lanes_at (Stp := ClaimNull (runCalls kR)) N.pre E.held (by omega) hmem hW (.inr ⟨g, s1, hQ, J⟩)).imp_right fun ⟨h1, h2⟩ ↦
      ⟨h1, h2, .inr ⟨s', b, r, rfl, _, _, _, _, _, m1, g, s1, ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
        ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
          fun _ ↦ W.line_live rfl, W, K⟩⟩, E.held, hQ,
          J⟩⟩

/-- **From 1856 with a pool to 2009**: the steps' lanes written, or the stop of a claim after one of its `calloc`s failed. -/
theorem Cx.EnvP.run1856_warm {s : MachineState} (hs : c.Warm1856 s) :
    Eventually (step1 Host.exe) (fun e ↦ ClaimNull (runCalls kR) e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧ c.Warm2009 s e) s := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, ht, -, -, hA⟩ := hs
  obtain ⟨i, rfl | rfl⟩ := id St.args
  swap
  · exact absurd rfl hL
  have h8 := E.si8
  have hsi := E.si
  have hmem : 0 < c.a.mem.len := by obtain ⟨κ, hκ⟩ := E.memLen; rw [hκ]; exact Nat.two_pow_pos κ
  refine (site_null E.code.main E.code.run E.code.lanes E.code.linear St.pre hL (St.off.symm ▸ E.drain) E.budget E.claim E.job E.linear (ht.symm ▸ E.lone) hA).mono fun e he ↦ ?_
  have h9 := lanes_at (Stp := ClaimNull (runCalls kR)) St.pre hL (by omega) hmem (cut_window hA) (he.imp id fun he ↦ ⟨g, s, cut_stack hA, he⟩)
  rcases he with he | he
  · exact .inl he
  · exact h9.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h2, rt₀, σ1, T, p, wp, sc, _, m1, g, s, St, hL, cut_stack hA, he⟩

/-- **From 1856 to 2009**, with no pool at 1856 or with one: the steps' lanes written, or a stop. `hnull`: a claim's stop is a stop, where a run comes to it from 1856. -/
theorem Cx.EnvP.to2009 (hnull : ∀ s e, ¬ c.Stp s → s.pc = Host.addrOf (c.cd + 1856) → Runs Host.exe s e → ClaimNull (runCalls kR) e → c.Stp e) {s : MachineState} (hs : c.Cold1856 s ∨ c.Warm1856 s) :
    Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧ (c.Cold2009 s e ∨ c.Warm2009 s e)) s := by
  by_cases hst : c.Stp s
  · exact .done _ (.inl hst)
  have hpc : s.pc = Host.addrOf (c.cd + 1856) := by
    rcases hs with ⟨_, hA⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hA⟩ <;> exact hA.pc
  have named : ∀ {P : MachineState → Prop}, Eventually (step1 Host.exe) (fun e ↦ (ClaimNull (runCalls kR) e ∨ c.Stp e) ∨ P e) s → Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨ P e) s := fun h ↦
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun e ⟨h, hr⟩ ↦ h.imp_left (·.elim (hnull s e hst hpc hr) id)
  rcases hs with hs | hs
  · exact named ((E.run1856_null hs).eventually (fun _ h ↦ h.imp .inl fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.imp (·.2) fun ⟨_, _, _, h, _⟩ ↦ nomatch h⟩) (fun _ h ↦ .inl (.inr h))
      fun _ _ _ _ _ h ↦ h.imp .inl fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.elim (fun h ↦ nomatch h.1) fun ⟨_, _, _, _, h⟩ ↦ .inr h.warm⟩)
  · exact named ((E.run1856_warm hs).mono fun _ h ↦ h.imp .inl fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, .inr h3⟩)

omit E in
/-- `Cx.EnvP.run1856_null` where each failed allocation is a stop. -/
theorem Cx.EnvOf.run1856_call (E : c.EnvBut 2010 Sr Sd S2 Sm kt kj kR kL kLin kc km) {s : MachineState} (hs : c.Cold1856 s) :
    SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp (fun o e ↦ c.Stp e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧
      (o = none ∧ c.Cold2009 s e ∨ ∃ s' b r, o = some (s', b, r) ∧ c.Warm2009By r s e)) s :=
  (E.run1856_null hs).mono fun _ _ h ↦ h.imp_left fun h ↦ E.fail _ (runCalls_fail h)

omit E in
/-- `Cx.EnvP.to2009` where each failed allocation is a stop. -/
theorem Cx.EnvOf.to2009 (E : c.EnvBut 2010 Sr Sd S2 Sm kt kj kR kL kLin kc km) {s : MachineState} (hs : c.Cold1856 s ∨ c.Warm1856 s) :
    Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧ (c.Cold2009 s e ∨ c.Warm2009 s e)) s :=
  E.toEnvP.to2009 (fun _ _ _ _ _ h ↦ E.fail _ (runCalls_fail h)) hs

end

/-! ## The joined arms -/

/-- The arms' premises at a host where the function is placed give those of each stretch. -/
theorem Cx.Env.but [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (e : Nat) : c.EnvBut e Sr Sd S2 Sm kt kj kR kL kLin kc km :=
  { E.toEnvOf with code := E.code.but e }

section
variable [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km)
include E

/-- **1856 to 2656 from a start with a pool.** -/
theorem Cx.Env.nest1856 {s : MachineState} (hs : c.Warm1856 s) : c.Nest s := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, ht, hP, hpl, hA⟩ := hs
  obtain ⟨κ, hκ⟩ := E.memLen
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  have := E.stopOk i
  have h8 := E.si8
  have hsi := E.si
  have hcl := E.claim
  have hbu := E.budget
  obtain ⟨σw, W⟩ := state_window St.pre hL (by omega) hP hpl hA
  exact .inr ⟨hA.pc, .inr ⟨rt₀, σ1, T, p, wp, sc, _, m1, σw, St, hL, W⟩,
    (nested_run (Stp := c.Stp) (S2 := S2) (Sm := Sm) E.code.main E.code.run E.code.lanes E.code.linear E.code.counters
        E.code.memory St.pre hL
      (St.off.symm ▸ E.drain) hbu hcl E.job E.drainS E.sr E.sm E.linear (ht.symm ▸ E.lone) E.free E.memcpy E.memcpyM
          (κ := κ) hκ
      E.taus (E.fills T p wp sc St.off) hA W).mono fun _ hx ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦
        ⟨h1, h2, h3.mono fun _ hx ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.mono fun _ ⟨h4, h5⟩ ↦
          ⟨h4, rt₀, σ1, T, p, wp, sc, _, m1, St, h5⟩⟩⟩⟩

/-- **From 1038 with the pool that D1 set up.** -/
theorem Cx.Env.movedArm : c.MovedArm := fun _ hs ↦
  ((E.but 1856).run1038 hs).mono fun _ h ↦ h.elim E.nest1856 .inl

/-- `Cx.EnvP.coldArm_call` where the function is placed. -/
theorem Cx.Env.coldArm_call {s : MachineState} (hs : c.Cold1038 s) : SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp (fun o e ↦ c.Stp e ∨ o = none ∧ c.Cold1856 e ∨
    ∃ s b r, o = some (s, b, r) ∧ D2.Cold2By c.rt c.Si c.S c.σ0 c.n c.pool c.wp0 c.cell c.tb c.off c.line c.a0 c.cd c.m0 s.data r e) s :=
  (E.but 1856).coldArm_call hs

/-- **From 1038 with no pool** to 1856, or to 1069 where D2 has set the pool up, or to a stop. -/
theorem Cx.Env.coldArm : c.ColdArm := (E.but 1856).coldArm

/-- **From 1069 with the pool that D2 set up.** -/
theorem Cx.Env.arm1069 : c.Arm1069 := fun _ he ↦
  ((E.but 1856).run1069 he).mono fun _ h ↦ h.elim E.nest1856 .inl

/-- `Cx.EnvOf.run1856_call` where the function is placed. -/
theorem Cx.Env.run1856_call {s : MachineState} (hs : c.Cold1856 s) :
    SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp (fun o e ↦ c.Stp e ∨ e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧
      (o = none ∧ c.Cold2009 s e ∨ ∃ s' b r, o = some (s', b, r) ∧ c.Warm2009By r s e)) s :=
  (E.but 2010).run1856_call hs

/-- **From 1856 with no pool to 2009**: the steps' lanes written, still with no pool, or with the one that D3 set up;
or a stop. -/
theorem Cx.Env.run1856 {s : MachineState} (hs : c.Cold1856 s) :
    Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨
    (e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧ (c.Cold2009 s e ∨ c.Warm2009 s e))) s :=
  (E.run1856_call hs).eventually (fun _ h ↦ h.imp_right fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.imp (·.2) fun ⟨_, _, _, h, _⟩ ↦ nomatch h⟩) (fun _ ↦ .inl)
    fun _ _ _ _ _ h ↦ h.imp_right fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.elim (fun h ↦ nomatch h.1) fun ⟨_, _, _, _, h⟩ ↦ .inr h.warm⟩

/-- **The arm from 1856**, with the window there. -/
theorem Cx.Env.arm1856 (hw : ∀ s, c.Cold1856 s → c.coldWin s.data) : c.Arm1856 := fun s hs ↦ ⟨hw s hs, E.run1856 hs⟩

/-- **The arm from 2009 with a pool.** -/
theorem Cx.Env.movedEnd9 : c.MovedEnd9 := by
  have := E.panicOk
  have hcl := E.claim
  have hbu := E.budget
  exact Cx.movedEnd9 E.code.main E.code.counters E.code.memory E.drain
      (by omega) E.drainS E.sr E.sm E.free E.memcpy E.memcpyM E.memLen E.taus
    fun T p wp sc ho ↦ (E.fills T p wp sc ho).named E.fail

/-- **118 to 2656 with no pool at 118**, from `cold_1038` and the arms still open: one thread, the window at 1856 with
no pool, and the fills
that set the pool up. -/
theorem Cx.Env.join (h0 : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩) (h1 : c.OneArm)
    (hw : ∀ s, c.Cold1856 s → c.coldWin s.data) (h9 : c.ColdEnd9) :
    Eventually (step1 Host.exe) c.Nest ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
  Cx.join E.held h0 h1 E.movedArm E.coldArm E.arm1069 (E.arm1856 hw) h9 E.movedEnd9

end

end

#guard_axioms Cx.EnvP.front
#guard_axioms Cx.EnvOf.to2009
#guard_axioms Cx.Env.movedArm
#guard_axioms Cx.Env.coldArm
#guard_axioms Cx.Env.arm1069
#guard_axioms Cx.Env.coldArm_call
#guard_axioms Cx.Env.run1856_call
#guard_axioms Cx.Env.run1856
#guard_axioms Cx.Env.join
#guard_axioms Cx.Warm2009By.warm

end ProverAsm.Contract.Prove.EntryImage
