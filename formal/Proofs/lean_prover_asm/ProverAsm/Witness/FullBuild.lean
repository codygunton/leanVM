module

public import ProverAsm.Witness.StopTopology
public import ProverAsm.Witness.StopPoolRun
public import ProverAsm.Witness.AbortChain
public import ProverAsm.Layout.X64.Build.S1
import ProverAsm.Layout.X64.Build.Start
import ProverAsm.Runtime.X64.MaskedCall
import ProverX64V3Clmul.Runtime.EachState
import ProverAsm.Heavy

/-!
# The build of the tables where the heap is full (x86-64)

With a full heap of the model library, the first call of the build, `malloc` for the buffer of the powers, returns null, and the run from directive 118 is at `raw_vec::handle_error` (`build_stops`).

- `fullRt B L`: the model library's runtime in the states with a full heap and the live blocks `L`. **`malloc` meets its contract there** (`malloc_full_spec`), and so no call of `malloc` gives a block: a live block that was not there before contradicts the invariant.
- **`OffSetups`**: no run from a state comes to the entry of `TOPOLOGY`'s setup, nor to the one of `POOL`'s. Then the conditions on the system at these entries hold (`OffSetups.system`).
- **`build_off`**: this holds for the build's start with a full heap.

**The run stops at its first allocation**: nothing here is about a run that completes the build or a setup.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.X64.Build
open ProverAsm.Witness.Abort (ChainPlaced chain abort_runs at_index label_next)
open ProverAsm.Witness.StopPool (codeE)
open ProverAsm.Runtime.LibcWitness.TopoStop (codeI)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-! ## The runtime with a full heap -/

/-- **The model library's runtime in the states with a full heap and the live blocks `L`.** -/
def fullRt (B : Nat) (L : List (BitVec 64 × Nat)) : Runtime where
  budget := B
  Inv σ d := (∃ h, HeapInv σ d h) ∧ Full d ∧ σ.live = L
  inv_frame σ d d' := fun ⟨hi, hf, hl⟩ he ↦ ⟨(wrt B).inv_frame σ d d' hi he, let ⟨_, h⟩ := hi
    ⟨hf.bump.of_agree fun i h8 ↦ he _ (h.ownBump i (by omega)), hf.thr.of_agree fun i h8 ↦ he _ (h.ownThr h8)⟩, hl⟩
  current := (wrt B).current
  pre _ := True
  inv_rec σ d := fun h ↦ (wrt B).inv_rec σ d h.1
  inv_tls σ σ' d := fun h h' ↦ (wrt B).inv_tls σ σ' d h.1 h'.1

/-- **No run from `s` comes to the entry of a setup.** -/
def OffSetups [Host] (s : MachineState) : Prop := ∀ st, Runs Host.exe s st → st.pc ≠ Kraken.label! topologyInitLabel ∧ st.pc ≠ Kraken.label! poolInitLabel

/-- The entry of a setup. -/
def AtSetup [Kraken.Labels] (a : Int64) : Prop := a = Kraken.label! topologyInitLabel ∨ a = Kraken.label! poolInitLabel

/-- The two setups and the functions that end a run with no memory are placed. -/
structure SetupsPlaced [Host] : Prop where
  topology : ∃ k, Placed codeI k
  pool : ∃ k, Placed codeE k
  chain : ∃ k0 k1 k2 k3 k4, ChainPlaced k0 k1 k2 k3 k4
  apart : AbortApart

end

public section

/-- The conditions on the system speak of the setups' entries only. -/
theorem OffSetups.system [Host] {s : MachineState} (h : OffSetups s) : SetupSystem s :=
  ⟨fun _ hr ↦ absurd rfl (h _ hr).1, fun _ hr ↦ absurd rfl (h _ hr).2⟩

/-- **`malloc` with a full heap meets its contract**, in the runtime whose live blocks do not change. -/
theorem malloc_full_spec [Host] {k B S : Nat} {L : List (BitVec 64 × Nat)} (hp : NativeRustcX64.Placed lib0 k) : MallocSpec (fullRt B L) S := fun σ m ⟨hpre, _, hr⟩ ↦
  (malloc_none (Wr := fun _ ↦ True) hp hpre.2.1.2.1 (stackOk_zero hpre.1) rfl rfl).step1.monoR fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨h1, h2, ⟨σ, rtPost_same hpre ⟨h5, fun p h ↦ by rw [h3]; exact h⟩ h3 _, .inl ⟨h4, rfl⟩, holeKept_of_eq h3⟩, h6.trans hr.2⟩

section
variable [Host] {k : Nat} {B S : Nat} {σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Host] in
/-- The build's start for the runtime with a full heap. -/
theorem buildPre_full [Kraken.Labels] (h : BuildPreAt cold (wrt B) S σ T pool wp cell tb sc proveBuildLoc a m0) (hf : Full m0.dmem) : BuildPreAt cold (fullRt B σ.live) S σ T pool wp cell tb sc proveBuildLoc a m0 := by
  obtain ⟨h1, h2, h3, ⟨r1, r2, r3⟩, h5⟩ := h
  exact ⟨h1, h2, h3, ⟨r1, ⟨r2, hf, rfl⟩, r3⟩, h5⟩

/-- **The build with a full heap stops at its first allocation**: from directive 118 the run comes to `raw_vec::handle_error`. -/
theorem build_stops {kl : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hl : NativeRustcX64.Placed lib0 kl) (h : BuildPreAt cold (fullRt B σ.live) S σ T pool wp cell tb sc proveBuildLoc a m0)
    (h8 : 8 ≤ S) (ha : StopFacts a) (h0 : 0 < a.run.span) (hs : a.run.span < 2 ^ 64) : Eventually (step1 Host.exe) FailStop ⟨m0, Host.addrOf (k + 118)⟩ := by
  have : PanicOk (fun _ ↦ False) a := ⟨.inl ha⟩
  have hst : AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0) (startG (tb + addrOf inTaskDtpoffLabel) m0) ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (start_at h h8 (fun q hq hx ↦ hq (let ⟨r, hr, hin⟩ := hx; ⟨r, List.mem_append_left _ hr, hin⟩)) rfl).toRel
  -- no block is live that was not there at the start
  have none : ∀ {σ' : RtState} {b : BitVec 64 × Nat} {d : MachineData}, Along (fullRt B σ.live) S σ (tb + addrOf inTaskDtpoffLabel) m0 σ' d → ¬ ProverAsm.Commit.X64.Keep.FreshK σ σ' m0 b d := fun hA hF ↦
    hF.2.1 (hA.rt.1.2.2 ▸ hF.1)
  have n0 : ∀ {g : Nat → BitVec 64} {d : MachineData}, PB k (tb + addrOf inTaskDtpoffLabel) m0 g d → g 26 ≠ 0 := fun hB e ↦ by
    have h1 := hB.2.2.2.2.1 26 (by decide) (by decide)
    have h2 : ((sv σ0 26).eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0)).toNat = a.run.span := nS_span h
    rw [← h1, e] at h2
    have h3 : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have noZ : ∀ {g : Nat → BitVec 64} {st : MachineState}, ¬ AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ (PZ (fullRt B σ.live) S σ k (tb + addrOf inTaskDtpoffLabel) m0) g st := fun hA ↦ by
    obtain ⟨hB, _, hrb, hb⟩ := hA.p
    exact hb.elim (fun hb ↦ n0 hB hb.1) (none hrb)
  refine (c0_stepC (Stp := fun _ ↦ False) (Sr := 0) hp h h8 (malloc_full_spec hl) hst).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | ⟨g, hA⟩ | hs
  · exact (cM_stepC hp h h8 { hA with p := hA.p.1 }).mono fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ (noZ h).elim) (·.1)
  · exact (noZ hA).elim
  · exact hs.elim

end

section
variable [H : Host]

omit H in
private theorem setup_heads : codeI[0]? = some (.label topologyInitLabel) ∧ codeE[0]? = some (.label poolInitLabel) ∧ (∃ i, codeI[1]? = some (.instr i)) ∧ ∃ i, codeE[1]? = some (.instr i) := ⟨rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A function with the entry label of neither setup. -/
@[expose] def apartSetups (F : List Directive) : Bool := apart F codeI && apart F codeE

theorem clear_setups (hS : SetupsPlaced) {F : List Directive} (h : apartSetups F = true) : Clear AtSetup F := by
  intro k hF i hi hz hb
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, -, -⟩ := hS
  simp only [apartSetups, Bool.and_eq_true] at h
  obtain ⟨e1, e2, ⟨_, i1⟩, ⟨_, i2⟩⟩ := setup_heads
  rcases hb with hb | hb
  · exact off_entry hF h1 h.1 (List.getElem?_eq_some_iff.1 i1).1 (Sym.instr_size_pos (at_index h1 i1)) i hi hz (hb.trans (label_next h1 e1))
  · exact off_entry hF h2 h.2 (List.getElem?_eq_some_iff.1 i2).1 (Sym.instr_size_pos (at_index h2 i2)) i hi hz (hb.trans (label_next h2 e2))

/-- **The run after a failed allocation does not come to a setup.** -/
theorem abort_off (hS : SetupsPlaced) {p st : MachineState} (hp : FailStop p) (hr : Runs Host.exe p st) : ¬ AtSetup st.pc := by
  obtain ⟨k0, k1, k2, k3, k4, hch⟩ := hS.chain
  have ha : ∀ F ∈ chain, apartSetups F = true := by decide +kernel
  rcases abort_runs hch hS.apart.1 hS.apart.2 (AllocAbort.of_raw hp.1 hp.2) hr with rfl | h
  · rw [hp.1, show Kraken.label! rawVecHandleErrorLabel = _ from label_next hch.error (e := 0) rfl]
    exact clear_setups hS (ha _ (by simp [chain])) _ hch.error 1 (by decide) (Sym.instr_size_pos (at_index hch.error (e := 1) rfl))
  · obtain ⟨⟨⟨F, hF, k, hk, i, hi, hz, e⟩, -⟩, -⟩ := h.at hch
    rw [e]
    exact clear_setups hS (ha F hF) k hk i hi hz

/-- **A run that stops at its first allocation comes to no setup**, if it does so on the host where the setups' entries are masked too. -/
theorem off_of_masked (hS : SetupsPlaced) {s : MachineState} (h : Eventually (step1 (@Host.exe (H.mask (AtBad AtSetup)))) FailStop s) : OffSetups s := fun st hr ↦ by
  have key : ¬ AtSetup st.pc := by
    rcases each_state (I := fun s ↦ ¬ AtSetup s.pc) (eventually_shut h) hr with h1 | ⟨p, hp, hr'⟩
    · exact h1
    · exact abort_off hS hp hr'
  exact ⟨fun e ↦ key (.inl e), fun e ↦ key (.inr e)⟩

omit H in
private theorem code_apart : apartSetups ProverX64V3Clmul.Prove.CpuProveExecution.code = true := by decide +kernel

omit H in
theorem lib_apart : apartSetups lib0 = true := by decide +kernel

/-- **The build with a full heap comes to no setup.** -/
theorem build_off {k kl B S : Nat} {σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} (hS : SetupsPlaced)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hl : Placed lib0 kl) (h : BuildPreAt cold (wrt B) S σ T pool wp cell tb sc proveBuildLoc a m0) (hf : Full m0.dmem) (h8 : 8 ≤ S) (ha : StopFacts a)
    (h0 : 0 < a.run.span) (hs : a.run.span < 2 ^ 64) : OffSetups ⟨m0, Host.addrOf (k + 118)⟩ := by
  refine off_of_masked hS ?_
  have r := @build_stops (H.mask (AtBad AtSetup)) k B S σ T cold pool wp cell tb sc a m0 kl (hp.mask fun i hi hz ↦ clear_setups hS code_apart _ hp i hi hz) (hl.mask fun i hi hz ↦ clear_setups hS lib_apart _ hl i hi hz)
    (by rw [mask_inst]; exact buildPre_full h hf) h8 ha h0 hs
  rw [mask_addrOf, mask_inst] at r
  exact r

end

end

#guard_axioms malloc_full_spec
#guard_axioms build_stops
#guard_axioms build_off

end ProverAsm.Witness.StopRun
