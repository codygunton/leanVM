module

public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.WarmReturn
import ProverAsm.Heavy

/-!
# The build from a start with a pool, in three stretches

`WarmStart.build` is the run from 118 to 2656 on one host. Here are its stretches, each with what the next one takes, and each at a host where `prove_execution` is placed but for the directive at the stretch's end (`BuildCodeBut`):

- `WarmStart.to1856`: 118 to 1856 (`Warm18`), or a failed allocation; `Warm18.window`: the window there;
- `WarmStart.to2009`: from there to 2009 (`Warm20`), the steps' lanes written;
- `WarmStart.to2656`: from there to 2656, with the build's result.

The facts are those of the run at the runtime that owns the hole's unmapped bytes (`holeRt`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **1856 in the run from a start with a pool**, whose frame is `m`. -/
def Warm18 [Host] (rt : Runtime) (S cd : Nat) (σ : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s : MachineState) : Prop :=
  ∃ g, AtT cd m c1856 (S3.PD none (holeRt rt m.dmem) S (withHole σ m.dmem) T pool wp (tb + addrOf workerIdDtpoffLabel) sc ((onFoot a m).mappedIn m.dmem) cd tb m) g s

/-- **2009 in that run**, from the state `s` at 1856. -/
def Warm20 [Host] (rt : Runtime) (S cd : Nat) (σ : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s e : MachineState) : Prop :=
  ∃ g, (g 94, g 95) = stackQ s.data ∧ JoinedAt none (holeRt rt m.dmem) S (withHole σ m.dmem) T pool wp (tb + addrOf workerIdDtpoffLabel) sc ((onFoot a m).mappedIn m.dmem) cd tb m g s e

end

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {s e : MachineState} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- The arguments' facts at 118, with the hole owned. -/
private theorem WarmStart.hole (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hspan : a.run.span < 2 ^ 60) :
    BuildPreAt none (holeRt rt m.dmem) S (withHole σ m.dmem) T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc ((onFoot a m).mappedIn m.dmem) m ∧ StopFacts ((onFoot a m).mappedIn m.dmem) ∧ TausFit a.layout := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  refine ⟨buildPre_hole F.eight F.buildPre, ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩, ?_⟩
  have h := F.admitted
  rw [F.layout] at h ⊢
  exact tausFit_of_layoutOf h

/-- **118 to 1856.** -/
theorem WarmStart.to1856 (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (K : BuildCodeBut 1856 cd kt kj kR kL kn kc km) (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn) :
    Eventually (step1 Host.exe) (fun s ↦ Warm18 rt S cd σ T pool wp tb sc a m s ∨ FailStop s) ⟨m, Host.addrOf (cd + 118)⟩ := by
  have h1 := C.budget
  have h2 := C.claim
  have h3 := C.fillD
  have e : drainFrame = 128 := rfl
  obtain ⟨hpre, hf, -⟩ := F.hole hspan
  exact build_cut hpre hf K.main K.gPowers K.padTail hpA hc C.pad (malloc_hole C.malloc) (calloc_hole C.calloc) (realloc_hole C.realloc) (posix_memalign_hole C.aligned) (free_hole C.free) (memset_hole C.memset)
    (tls_get_addr_hole C.tls) C.plt (by rw [F.offEq]; exact drainSpec_hole C.drain) (by show rt.budget + 48 ≤ Sd; omega) (by omega)

/-- **The window at 1856.** -/
theorem Warm18.window (h : Warm18 rt S cd σ T pool wp tb sc a m s) (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) :
    ∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m s.data := by
  obtain ⟨g, hA⟩ := h
  have hP := F.placed
  obtain ⟨_, W⟩ := state_window (F.hole hspan).1 hL F.eight ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩
    (fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩) hA
  exact window_unhole W

/-- **1856 to 2009**, the steps' lanes written in the window of 1856. -/
theorem WarmStart.to2009 (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (K : BuildCodeBut 2010 cd kt kj kR kL kn kc km) (h : Warm18 rt S cd σ T pool wp tb sc a m s) :
    Eventually (step1 Host.exe) (fun e ↦ FailStop e ∨ e.pc = Host.addrOf (cd + 2009) ∧ KsAt e.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧ Warm20 rt S cd σ T pool wp tb sc a m s e) s := by
  obtain ⟨g, hA⟩ := h
  obtain ⟨hpre, hf, -⟩ := F.hole hspan
  have := StopOk.failStop hf
  have h3 := C.fillD
  have hmem : 0 < a.mem.len := by obtain ⟨κ, hκ⟩ := hf.memLen; exact lt_of_lt_of_eq (Nat.two_pow_pos κ) hκ.symm
  refine (site_2009 (rt := holeRt rt m.dmem) (Stp := FailStop) K.main K.run K.lanes K.linear hpre hL (by rw [F.offEq]; exact drainSpec_hole C.drain) C.budget C.claim (by omega) C.linear (loneLib_hole (F.tbs.symm ▸ C.lone)) hA).mono fun e he ↦ ?_
  have h9 := lanes_at (Stp := FailStop) hpre hL F.eight hmem (cut_window hA) (he.imp id fun he ↦ ⟨g, s, cut_stack hA, he⟩)
  rcases he with he | he
  · exact .inl he
  · exact h9.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h2, g, cut_stack hA, he⟩

/-- **2009 to 2656**, with the build's result. -/
theorem WarmStart.to2656 (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (K : BuildCodeBut 2656 cd kt kj kR kL kn kc km) (hfc : S4.FillsCode) (h : Warm20 rt S cd σ T pool wp tb sc a m s e) :
    Eventually (step1 Host.exe) (fun st ↦ FailStop st ∨ st.pc = Host.addrOf (cd + 2656) ∧ BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧
      StackAt (stackQ s.data) st.data) e := by
  obtain ⟨g, hQ, J⟩ := h
  obtain ⟨hpre, hf, hτ⟩ := F.hole hspan
  have := StopOk.failStop hf
  have h1 := C.budget
  have h2 := C.claim
  have h3 := C.fillD
  have h4 := C.pad
  have h5 := C.copyM
  obtain ⟨κ, hκ⟩ := hf.memLen
  exact (run_2009 (Stp := FailStop) (Q := stackQ s.data) K.main K.counters K.memory hpre hL (by rw [F.offEq]; exact drainSpec_hole C.drain) (by show rt.budget + 480 ≤ Sd; omega) (by omega) (by omega) C.copyM
    (free_hole C.free) (memcpy_hole C.memcpy) (memcpy_hole C.memcpyM) hκ hτ (C.fills K.main hfc FailStop m.dmem T pool wp sc F.offEq) (.inr ⟨g, s, hQ, J⟩)).bind fun _ h ↦
      h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ h.2.2.mono fun _ ⟨h6, h7, h8⟩ ↦ .inr ⟨h6, buildPost_unhole h7, h8⟩

end

#guard_axioms WarmStart.to1856
#guard_axioms WarmStart.to2009
#guard_axioms WarmStart.to2656

end ProverAsm.Contract.Prove.EntryImage
