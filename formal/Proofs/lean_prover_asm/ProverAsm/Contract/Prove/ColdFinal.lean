module

public import ProverAsm.Contract.Prove.ColdEnd
public import ProverAsm.Layout.X64.Build.S2Cold
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 with no pool at 118

- `Cx.Env.first`: 118 to 1038 (`cold_1038`); `Cx.Env.first_call`: with the setup's call and return named.
- `Cx.Env.oneArm`: with one thread the start itself is a start with a pool of one thread.
- `Cx.Env.run`: the run, 118 to 2656;
- `Cx.EnvP.to2656`: 2009 to 2656, for stops that need not have every failed allocation.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverX64V3Clmul.Hints (tableLabel)
open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime.X64.DispSite (SetupNamed SetupRun)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The dispatcher's block, and the contracts before 1038**: the allocator, `__tls_get_addr`, `reserve` and the sort.
-/
structure Cx.Head [Host] (c : Cx) (Sr Ss : Nat) : Prop where
  ss : Ss + 8 ≤ c.S
  dispatcher : c.σ0.tls 0 = c.tb
  malloc : MallocSpec c.rt Sr
  tls : TlsGetAddrSpec c.rt Sr c.tb
  plt : PltJmp "__tls_get_addr"
  alloc : RustAllocSpec c.rt Sr
  reserve : ReserveS c.Stp c.rt Sr
  sort : SortS c.Stp c.rt Ss

/-- **What the fills take**: their stack and their contracts, with a pool and with none. -/
structure Cx.Fills [Host] (c : Cx) (Sf Sp : Nat) : Prop where
  sf : Sf + 8 ≤ c.S
  sp : Sp + 8 ≤ c.S
  columns : NCommittedSpec
  padding : PaddingKeptSpec c.rt Sp
  cold : ProverAsm.Layout.TableFill.ColdFillsSpecS c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off)
    c.Stp
  warm : ProverAsm.Layout.TableFill.FillsSpecS c.rt Sf c.cell c.tb c.off

/-- **1038**: no call of the setup is named and the state is `Cold1038`, or with the pool of the setup's call `r` (`Cx.First`). -/
def Cx.FirstBy [Host] (c : Cx) (o : Option (MachineState × MachineState × SetupRun)) (e : MachineState) : Prop :=
  (o = none ∧ c.Cold1038 e ∨ 2 ≤ c.n ∧ ∃ s b r, o = some (s, b, r) ∧ MovedAt c.S c.σ0 [lineBlock c.line] c.tb c.off c.prog c.img c.steps c.a c.n c.line c.m0 fun σ1 p wp sc m1 ↦ p = r.p ∧ wp = r.wp ∧
    ∃ g, AtB c.cd σ1 c.n sc (onFoot c.a m1) c.it m1 c1038 (PE c.rt c.S σ1 c.n p wp c.cell sc (onFoot c.a m1) c.cd c.tb c.it m1) g e) ∨ c.Stp e

end

public section

variable [Host] {c : Cx} {Sr Ss Sd S2 Sm kt kj kR kL kLin kc km : Nat}

/-- **A start with no pool and one thread is a start with a pool of one thread.** -/
theorem WarmStartAt.one {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram}
    {κ : Nat} {img : MemoryImage κ}
    {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData}
    (hl : ImageLink proveImage tb)
    (F : WarmStartAt (some 1) rt S σ tb off prog img steps a 1 pool wp sc m) : WarmStart rt S σ tb off prog img steps a
    1 pool wp sc m := by
  have R := F.ready
  have n2 : ¬ 2 ≤ 1 := by decide
  have hn : NoWrap (tb + addrOf workerIdDtpoffLabel) 8 :=
      hl.noWrap (Obj.region (setupObj_in setup_sub_prove worker_obj))
  exact { F with
    ready := ⟨⟨R.topo, fun h ↦ absurd h n2, R.worker, R.tls, by rw [F.tbs], hn, fun h ↦ absurd h n2, R.mapped,
        R.noPanic⟩, R.cellsGot,
      fun h ↦ absurd h n2, fun h ↦ absurd h n2, fun _ h0 hi _ ↦ absurd hi (by omega)⟩ }

/-- **The start with one thread keeps itself.** -/
theorem StartKept.refl {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram}
    {κ : Nat} {img : MemoryImage κ}
    {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {line : BitVec 64 × Nat} {m : MachineData}
    (F : WarmStartAt (some 1) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m) :
    StartKept S σ tb (tb + addrOf workerIdDtpoffLabel) [lineBlock line] a m σ 1 pool wp (coldScratch tb off line) m :=
        by
  have G := F.gone_line
  have regs : ∀ {q}, InRegions ((coldScratch tb off line).regions 1) q →
      InRange (Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes))).1 scratchCellBytes q ∨
          InRange (lineBlock line).1 (lineBlock line).2 q := by
    rintro q ⟨r, hr, hq⟩
    obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (by rw [← scratchCell_obj F.loader.scratch]; exact hq)
    · obtain rfl := List.mem_singleton.mp hr
      exact .inr hq
  exact {
    goneLive := G.live
    setup := fun h ↦ absurd h (by decide)
    goneCaller := G.caller
    goneTables := G.tables
    same := fun _ _ ↦ rfl
    tables := fun _ _ ↦ rfl
    table := fun q hq ↦ by
      have ht : (Obj.static (tableLabel, ProverX64V3Clmul.Hints.tableBytes)).In proveImageAll ∧ ∀ o ∈ setupObjs, o ≠ .static (tableLabel, ProverX64V3Clmul.Hints.tableBytes) := by decide +kernel
      have hn : ∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q := fun o ho hx ↦ obj_disjoint F.link (setupObj_in setup_sub_proveAll ho) ht.1 (ht.2 o ho) hx hq
      refine ⟨rfl, fun hx ↦ ?_, fun hx ↦ (regs hx).elim (hn _ scratch_obj) fun hx ↦ ?_⟩
      · obtain ⟨o, ho, -, hin⟩ := shared_one hx
        exact hn o ho hin
      · obtain ⟨-, h⟩ := F.image _ (Obj.region (tb := tb) ht.1)
        exact (h q hq).2 _ (G.live _ (List.mem_singleton_self _) (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)) hx
    live := fun _ hb _ ↦ hb
    own := fun _ hq ↦ .inl hq
    caller := rfl
    trace := rfl
    fresh := fun _ hb ↦ .inl hb
    fixed := fun q ⟨r, hr, hq⟩ ↦ ⟨rfl, fun hx ↦ by
      obtain ⟨o, ho, -, hin⟩ := shared_one hx
      exact obj_fixed F.link (setupObj_in setup_sub_proveAll ho) hr hq hin, fun hx ↦ by
      rcases regs hx with hx | hx
      · exact obj_fixed F.link (setupObj_in setup_sub_proveAll scratch_obj) hr hq hx
      · obtain ⟨-, h⟩ := F.image r (fixed_region hr)
        exact (h q hq).2 _ (G.live _ (List.mem_singleton_self _) (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)) hx⟩
    off := fun q hq ↦ ⟨fun hx ↦ by
      obtain ⟨o, ho, -, hin⟩ := shared_one hx
      exact hq.image ⟨_, Obj.region (setupObj_in setup_sub_prove ho), hin⟩, fun hx ↦ by
      rcases regs hx with hx | hx
      · exact hq.image ⟨_, Obj.region (setupObj_in setup_sub_prove scratch_obj), hx⟩
      · exact hq.gone ⟨_, List.mem_singleton_self _, hx⟩⟩ }

/-- **The window at 1856**, with no pool or with one that the build set up. -/
theorem Cx.window_at (F : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0) (hl : ImageLink proveImage c.tb) (hi : ImageOffFrame c.S c.tb c.m0)
    (hc : ColdAt proveImage c.rt c.σ0 c.tb c.off c.line c.m0) (hL : c.a.LanesHeld) {s : MachineState} (hs : c.Cold1856 s ∨ c.Warm1856 s) : c.Window s.data := by
  rcases hs with ⟨g, hA⟩ | ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL', ht, hP, hpl, hA⟩
  · exact .inl (cold_window hl hi hc F.buildPre hL F.eight hA)
  · obtain ⟨σw, W⟩ := state_window St.pre hL' F.eight hP hpl hA
    exact .inr ⟨rt₀, σ1, T, p, wp, sc, a1, m1, σw, St, hL', W⟩

/-- **From 2009 to 2656** with two threads or more, with no pool at 2009 or with one: the build's result, or a stop. `hf`: the tables' fills for each place of the pool; `hpad`: the `padding` functions, with their stops in `c.Stp`. -/
theorem Cx.EnvP.to2656 (E : c.EnvP (BuildCodeBut 2656 c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm) {Sf Sp : Nat} (hSf : Sf + 8 ≤ c.S) (hSp : Sp + 8 ≤ c.S) (hnc : NCommittedSpec) (hpad : S4.PaddingS c.Stp c.rt Sp)
    (hcf : ProverAsm.Layout.TableFill.ColdFillsSpecS c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off) c.Stp) (hfs : ProverAsm.Layout.TableFill.FillsSpecS c.rt Sf c.cell c.tb c.off)
    (hf : ∀ T p wp sc, sc.off = c.off → FillsRunP c.Stp c.rt c.S c.cd T p wp c.cell c.tb sc) (hn : 2 ≤ c.n) {s e : MachineState}
    (h : c.Cold2009 s e ∨ c.Warm2009 s e) : Eventually (step1 Host.exe) (fun st ↦ c.Stp st ∨ st.pc = Host.addrOf (c.cd + 2656) ∧ c.Ended s.data st.data) e := by
  have := E.panicOk
  have hcl := E.claim
  have hbu := E.budget
  have H : Eventually (step1 Host.exe) (c.Last s.data) e := h.elim (fun h ↦ E.coldEnd9 hSf hSp hnc hpad hcf hfs hn s e h) fun h ↦
    Cx.movedEnd9 E.code.main E.code.counters E.code.memory E.drain (by omega) E.drainS E.sr E.sm E.free E.memcpy E.memcpyM E.memLen E.taus hf s e h
  exact H.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ h.2.2.mono fun _ h ↦ .inr h

/-- `Cx.EnvP.to2656` where each failed allocation is a stop. -/
theorem Cx.EnvOf.to2656 (E : c.EnvBut 2656 Sr Sd S2 Sm kt kj kR kL kLin kc km) {Sf Sp : Nat} (I : c.Fills Sf Sp) (hf : ∀ T p wp sc, sc.off = c.off → FillsRun c.Stp c.rt c.S c.cd T p wp c.cell c.tb sc) (hn : 2 ≤ c.n) {s e : MachineState}
    (h : c.Cold2009 s e ∨ c.Warm2009 s e) : Eventually (step1 Host.exe) (fun st ↦ c.Stp st ∨ st.pc = Host.addrOf (c.cd + 2656) ∧ c.Ended s.data st.data) e :=
  E.toEnvP.to2656 I.sf I.sp I.columns (.of_fail E.fail I.padding) I.cold I.warm (fun T p wp sc ho ↦ (hf T p wp sc ho).named E.fail) hn h

section
variable (E : c.EnvBut 1856 Sr Sd S2 Sm kt kj kR kL kLin kc km) (H : c.Head Sr Ss)
include E H

/-- **118 to 1038.** -/
theorem Cx.EnvOf.first : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have hb := E.budget
  have hs := E.claim
  have : ∀ m, StopOk c.Stp (onFoot c.a m) := fun m ↦ E.stopOk (argFoot c.a m)
  exact cold_1038 (fun _ h ↦ h) E.code.main E.code.gPowers E.start E.reads E.link E.cold E.up E.threads E.si8 E.si
      E.drain
      (by omega) E.drainS (by omega)
    E.sr H.ss H.malloc H.tls H.plt H.alloc E.free H.reserve H.sort

/-- **118 to 1038, with the setup's call and return named.** -/
theorem Cx.EnvOf.first_call : SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp c.FirstBy ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have hb := E.budget
  have hs := E.claim
  have : ∀ m, StopOk c.Stp (onFoot c.a m) := fun m ↦ E.stopOk (argFoot c.a m)
  exact cold_1038_call E.code.main E.code.gPowers E.start E.reads E.link E.cold E.up E.threads E.si8 E.si
      E.drain
      (by omega) E.drainS (by omega)
    E.sr H.ss H.malloc H.tls H.plt H.alloc E.free H.reserve H.sort

/-- **118 to 1856 with no pool at 118**: with no pool there, or with the one that D1 or D2 set up, or a stop. -/
theorem Cx.EnvOf.to1856 : Eventually (step1 Host.exe) (fun s ↦ (c.Cold1856 s ∨ c.Warm1856 s) ∨ c.Stp s) ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
  E.front (E.first H)

end

variable (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (H : c.Head Sr Ss)
include E H

/-- `Cx.EnvOf.first` where the function is placed. -/
theorem Cx.Env.first : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
  (E.but 1856).first H

/-- `Cx.EnvOf.first_call` where the function is placed. -/
theorem Cx.Env.first_call : SetupNamed c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) c.Stp c.FirstBy ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
  (E.but 1856).first_call H

/-- **With one thread.** -/
theorem Cx.Env.oneArm : c.OneArm := fun hn ↦ by
  have hb := E.budget
  have hs := E.claim
  have h1 : c.n = 1 := by
    obtain ⟨-, -, -, -, -, -, h⟩ := E.start.ready.topo
    have h : 1 ≤ c.n := h
    omega
  have F := E.start
  rw [h1] at F
  have W := F.one E.link
  have : StopOk c.Stp (onFoot c.a c.m0) := E.stopOk (argFoot c.a c.m0)
  refine (build_1038 (Stp := c.Stp) E.code.main E.code.gPowers W.buildPre E.sr H.ss H.malloc H.tls H.plt E.drain (by
      omega) E.drainS (by omega) H.alloc E.free
    H.reserve H.sort).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  · exact E.movedArm s ⟨_, _, _, _, _, _, _, c.m0, g, ⟨rfl, rfl, rfl, ⟨_, .inl rfl⟩, W.buildPre, H.dispatcher, h1.symm,
      ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
        fun _ ↦ F.gone_line.live, W, StartKept.refl F⟩⟩, E.held, W.tbs,
      W.placed, W.places, hA⟩
  · exact .done _ (.inl hs)

omit H in
/-- **The window at 1856 with no pool.** -/
theorem Cx.Env.coldWin {s : MachineState} (hs : c.Cold1856 s) : c.coldWin s.data := by
  obtain ⟨g, hA⟩ := hs
  exact cold_window E.link E.offFrame E.cold E.start.buildPre E.held E.start.eight hA

/-- **118 to 2656 with no pool at 118.** -/
theorem Cx.Env.run {Sf Sp : Nat} (I : c.Fills Sf Sp) : Eventually (step1 Host.exe) c.Nest
    ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
  E.join (E.first H) (E.oneArm H) (fun _ hs ↦ E.coldWin hs) (E.coldEnd9 I.sf I.sp I.columns I.padding I.cold I.warm)

end

#guard_axioms Cx.Env.run
#guard_axioms Cx.Env.first_call
#guard_axioms Cx.EnvOf.to1856

end ProverAsm.Contract.Prove.EntryImage
