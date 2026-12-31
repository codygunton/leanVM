module

public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Layout.X64.Build.S4.FillAt
import ProverAsm.Heavy

/-!
# The build's run from 118 to the call of each table's fill (x86-64)

- `ColdLibsDf.fillSpecs`: the contracts that the calls take, from the library and the placed code;
- `WarmStart.fillCalls`: from a start with a pool, or with one thread, the run reaches the call of each table's fill (`WarmCall`), or a failed allocation;
- `coldCx_fillCalls`: from a start with no pool, the run reaches the call of each table's fill, with no pool (`ColdCall`) or with the one that the run
  set up (`WarmCall`), or a stop of this run.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

variable [Host]

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n t : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **The contracts of the methods of the tables**, from the library and the placed code. -/
theorem ColdLibsDf.fillSpecs (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    NCommittedSpec ∧ PaddingKeptSpec rt (Sr + 512) ∧ FillsSpecS rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off := by
  have h1 := C.fillB
  have h2 := C.fillS
  have h3 := C.fillD
  have h4 := C.fillL
  have e2 : drainFrame = 128 := rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := rt.budget) (Sd := Sd) h1 h2
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩, ⟨_, pC⟩,
      ⟨_, pI⟩, ⟨_, pF⟩,
    ⟨⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩⟩, ⟨_, n1⟩, ⟨_, n2⟩, ⟨_, n3⟩, ⟨_, n4⟩, ⟨_, n5⟩⟩ := hfc
  exact ⟨nCommitted_spec n1 n2 n3 n4 n5, paddingSpec q1 q2 q3 q4 q5 C.calloc (Nat.le_refl _),
    fills_spec pS pD pJ pK pA tS tD tJ tA pC pI pF (Sr := Sr) (Sd := Sd) (by omega) (by omega) b1 b2 b3
      b4 C.memcpy C.tls C.plt C.mem C.drain (keccak_claim tK pC pP b5 b6 b7)⟩

/-- **The contracts of the methods of the tables**, from the library and the placed code: `ColdLibsDf.fillSpecs`. -/
theorem ColdLibs.fillSpecs (C : ColdLibs rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    NCommittedSpec ∧ PaddingKeptSpec rt (Sr + 512) ∧ FillsSpecS rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off :=
  C.toDf.fillSpecs hfc

/-- **From a start with a pool the run reaches the call of each table's fill**, or a failed allocation. -/
theorem WarmStart.fillCalls (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) (ht : t < 6) :
    Eventually (step1 Host.exe) (fun s ↦ WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t s ∨ FailStop s)
      ⟨m, Host.addrOf (cd + 118)⟩ := by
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
  have h0 := C.pad
  have h1 := C.budget
  have h2 := C.claim
  have h3 := C.fillD
  obtain ⟨hnc, hpad, hfs⟩ := C.fillSpecs hfc
  refine (build_cut F.buildPre hf' hcode.main hcode.gPowers hcode.padTail hpA hcs C.pad C.malloc C.calloc C.realloc C.aligned C.free C.memset C.tls C.plt
    (F.offEq.symm ▸ C.drain) (by omega) (by omega)).bind fun s hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · refine (site_2009 (hs := hst) hcode.main hcode.run hcode.lanes hcode.linear F.buildPre hL (F.offEq.symm ▸ C.drain) h1 h2 (by omega) C.linear
      (F.tbs.symm ▸ C.lone) hA).bind fun e he ↦ ?_
    exact (S4.warm_calls (Q := (g 94, g 95)) (Sr := Sr) (Sp := Sr + 512) hcode.main F.buildPre hst (by omega) (by omega) C.free hnc (by omega) hpad hτ F.offEq (hfs.on _)
      F.placed F.tbs hL hmem (he.imp_right fun hy ↦ ⟨g, s, rfl, hy⟩) ht).mono fun _ hx ↦ hx.imp_left fun hx ↦ hx.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩
  · exact .done _ (.inr hx)

end

section
variable {c : Cx} {Sr Ss Sd S2 Sm kt kj kR kL kLin kc km Sf Sp t : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (I : c.Fills Sf Sp) (ht : t < 6)

/-- The call of table `t`'s fill in a run with no pool at 118, or a stop. -/
@[expose] def Cx.CallAt (c : Cx) (Sf t : Nat) (s : MachineState) : Prop :=
  (ColdCall c.Stp c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s ∨ WarmCall c.Stp c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s) ∨ c.Stp s

include E I ht

/-- **From 2009 with a pool.** -/
theorem Cx.Env.calls2009 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {Q : BitVec 64 × BitVec 64} {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hx : At2009 none c.Stp Q c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) : Eventually (step1 Host.exe) (c.CallAt Sf t) s := by
  obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
  obtain ⟨κ, hκ⟩ := E.memLen
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  exact (S4.warm_calls E.code.main St.pre (E.stopOk i) E.sr I.sf E.free I.columns I.sp I.padding E.taus St.off (I.warm.on _) W.placed W.tbs hL
    (by show 0 < c.a.mem.len; rw [hκ]; exact Nat.two_pow_pos κ) hx ht).mono fun _ hx ↦
      hx.imp_left fun hx ↦ .inr (hx.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)

/-- **From 1552 with a pool.** -/
theorem Cx.Env.calls1552 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) : Eventually (step1 Host.exe) (c.CallAt Sf t) s := by
  obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
  have hst : StopOk c.Stp a1 := by
    obtain ⟨i, rfl | rfl⟩ := St.args
    · exact E.stopOk i
    · exact absurd rfl hL
  obtain ⟨_, hA⟩ := hA
  refine (s3_run (Stp := c.Stp) E.code.main St.pre E.sr E.blockLanes hA).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨g, hA⟩ | h2
  · refine (site_2009 (hs := hst) E.code.main E.code.run E.code.lanes E.code.linear St.pre hL (St.off.symm ▸ E.drain) E.budget E.claim E.job E.linear
      (W.tbs.symm ▸ E.lone) hA).bind fun e he ↦ ?_
    exact E.calls2009 I ht (Q := (g 94, g 95)) St hL (he.imp_right fun hy ↦ ⟨g, s2, rfl, hy⟩)
  · exact .done _ (.inr h2)

/-- **From 118 with no pool the run reaches the call of each table's fill**, or a stop. -/
theorem Cx.Env.calls (H : c.Head Sr Ss) : Eventually (step1 Host.exe) (c.CallAt Sf t) ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have hcl := E.claim
  have hbu := E.budget
  have h8 := E.si8
  have hsi := E.si
  refine (E.first H).bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · refine (E.coldArm s hs).bind fun e he ↦ ?_
    rcases he with he | he | he
    · exact .done _ (.inr he)
    · refine (E.run1856 he).bind fun e2 h2 ↦ ?_
      rcases h2 with h2 | ⟨-, -, ⟨g, hQ, J⟩ | ⟨_, _, _, _, _, _, _, _, g, s1, St, hL, hQ, J⟩⟩
      · exact .done _ (.inr h2)
      · have C : S4.ColdIn c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a c.n c.pool c.wp0 c.line c.m0 :=
          ⟨E.start, E.cold, E.link, E.reads, E.threads⟩
        obtain ⟨κ, hκ⟩ := E.memLen
        exact C.calls E.code.main (E.stopOk _) I.sf E.taus E.sr E.free I.columns I.sp I.padding (by rw [hκ]; exact Nat.two_pow_pos κ) I.cold I.warm E.held
          (.inr ⟨g, e, hQ, J⟩) ht
      · exact E.calls2009 I ht St hL (.inr ⟨g, s1, hQ, J⟩)
    · obtain ⟨hpc, hn2, g, d, σ, m, σ', p, wp', h0, hT, En⟩ := he
      obtain ⟨m1, N, W, K⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast E.start.buildPre) En hn2 (by omega) hsi
      exact (D2.d2_warm E.code.main E.code.padTail N rfl hT h0 hpc E.drain (by omega) E.drainS).bind fun s1 h1 ↦
        E.calls1552 I ht ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
          ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
            fun _ ↦ W.line_live rfl, W, K⟩⟩ E.held h1
  · obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, -, -, -, hA⟩ := Cx.warm1038 E.held hs
    exact (D2.d2_run E.code.main E.code.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain) (by omega) E.drainS hA).bind fun s1 h1 ↦
      E.calls1552 I ht St hL h1
  · exact .done _ (.inr hs)

end

section
variable {G : MachineState → Prop} {rt : Runtime} {Sf Si off ret t n : Nat} {cell tb : BitVec 64} {a : BuildArgs} {s0 s : MachineState}

/-- A call with the stops of the run from `s0`, from the one that also stops where that run does not go. -/
theorem warmCall_untie (hr : Runs Host.exe s0 s) (h : WarmCall (fun e ↦ G e ∨ ¬ Runs Host.exe s0 e) rt Sf cell tb off ret a t s) :
    WarmCall G rt Sf cell tb off ret a t s := by
  obtain ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7, h8, (untie hr (h9.mono fun _ ↦ Or.symm)).mono fun _ hx ↦ hx.1.symm⟩

/-- The same with no pool. -/
theorem coldCall_untie (hr : Runs Host.exe s0 s) (h : ColdCall (fun e ↦ G e ∨ ¬ Runs Host.exe s0 e) rt Sf Si cell tb off ret a t n s) :
    ColdCall G rt Sf Si cell tb off ret a t n s := by
  obtain ⟨v, h1, h2, h3, σ, p, wp, sc, x, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨v, h1, h2, h3, σ, p, wp, sc, x, h4, h5, h6, h7, h8, (untie hr (h9.mono fun _ ↦ Or.symm)).mono fun _ hx ↦ hx.1.symm⟩

end

variable {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n t : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {line : BitVec 64 × Nat} {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **118 to the call of each table's fill, with no pool at 118**, for the prover's build; the stops are those of this run (`ColdEndStop`). -/
theorem coldCx_fillCalls (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (hd : σ.tls 0 = tb) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) (ht : t < 6) :
    Eventually (step1 Host.exe) (Cx.CallAt { coldCx rt S Si off n cd σ tb pool wp line prog img steps a m with
      Stp := ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ } (S - 8) t) ⟨m, Host.addrOf (cd + 118)⟩ := by
  have h := (coldCx_env F hL hspan hl hreads hi hc hn C hcode hfc hcs).calls (coldCx_fills C hfc) ht (coldCx_head C hd hpA hcs)
  exact (untie (.refl _) (h.mono fun _ ↦ Or.symm)).mono fun _ ⟨hx, hr⟩ ↦ hx.symm.imp_left (Or.imp (coldCall_untie hr) (warmCall_untie hr))

end

#guard_axioms WarmStart.fillCalls
#guard_axioms coldCx_fillCalls

end ProverAsm.Contract.Prove.EntryImage
