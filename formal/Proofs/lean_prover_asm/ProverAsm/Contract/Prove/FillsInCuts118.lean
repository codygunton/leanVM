module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Contract.Prove.FillsInOrder118
public import ProverAsm.Layout.X64.Build.S4.FillsThenEnd
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.ColdArms
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Contract.Prove.WarmReturn
import ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Heavy

/-!
# The six fills between the build's cuts, on one path (x86-64)

`fillsInOrder_run` has the six fills after 118, with no order against the cuts at 1856, 2009 and 2656. By the code the fills are the calls of one loop after 2009, and 2656 is after this loop. Here
one path has them all, in this order: the window (1856), the lanes' join (2009), the call and the return of each fill, the end of the build (2656).

- `CutsFills`: this order, with a free clause `K` for what comes from 2656 on;
- `chain_1856`: from 1856 with a pool; `Cx.Env.chain`: from 118 with no pool and two threads or more; `WarmStart.chain`: from 118 with a pool, or with one thread.

The fills' contracts are those of the runtime that also owns the hole's unmapped bytes (`holeRt`), since the walk from 118 to 2656 is at that runtime.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone FillsTo FillsToOf FillsTo.map FillsTo.first)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind LegRead namedLeg firstLeg leg_first)
open ProverAsm.Runtime.X64.DispSite (SetupBack)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open scoped List

set_option Elab.async false

@[expose] public section

/-- **The end `e` of the build (2656)** on the path `L`, after the states `C`, for the cut `w` at 1856, with the clause `K`; or a stop. -/
def EndOnOf [Host] (F : LegRead) (G : MachineState → Prop) (k : Nat) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (w : MachineState) (L C : List MachineState) : Prop :=
  ∃ e, F L G C e ∧ (G e ∨ e.pc = Host.addrOf (k + 2656) ∧ K w e L (C ++ [e]))

/-- **`EndOnOf` where each state is only named on the path.** -/
def EndOn [Host] (G : MachineState → Prop) (k : Nat) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (w : MachineState) (L C : List MachineState) : Prop :=
  EndOnOf namedLeg G k K w L C

/-- **The build's cuts with the fills between them, on the path `L` after the states `D`**, in this order: the window `w` (1856, `Win`), the join `j` of the lanes (2009, `Ks`), the call and the return
of each of the six fills (`Call`, `Done`), the end `e` of the build (2656) with `K`. The first stop ends the list. -/
def CutsFillsOf [Host] (F : LegRead) (G : MachineState → Prop) (k : Nat) (Win : MachineData → Prop) (Ks : MachineData → MachineData → Prop) (Call : Nat → MachineState → Prop)
    (Done : Nat → MachineState → MachineState → Prop) (Stp : MachineState → Prop) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (L D : List MachineState) : Prop :=
  ∃ w, F L G D w ∧ (G w ∨ (w.pc = Host.addrOf (k + 1856) ∧ Win w.data) ∧
    ∃ j, F L G (D ++ [w]) j ∧ (G j ∨ (j.pc = Host.addrOf (k + 2009) ∧ Ks w.data j.data) ∧ FillsToOf F L Call Done Stp (EndOnOf F G k K w L) 6 0 (D ++ [w] ++ [j])))

/-- **`CutsFillsOf` where each state is only named on the path.** -/
def CutsFills [Host] (G : MachineState → Prop) (k : Nat) (Win : MachineData → Prop) (Ks : MachineData → MachineData → Prop) (Call : Nat → MachineState → Prop)
    (Done : Nat → MachineState → MachineState → Prop) (Stp : MachineState → Prop) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (L D : List MachineState) : Prop :=
  CutsFillsOf namedLeg G k Win Ks Call Done Stp K L D

end

public section

variable [Host] {b s0 : MachineState} {C D : List MachineState} {G G' : MachineState → Prop} {k : Nat} {K K' : MachineState → MachineState → List MachineState → List MachineState → Prop} {L : List MachineState}

theorem EndOn.anti {w : MachineState} (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hd : D <+ C) (h : EndOn G k K w L C) : EndOn G k K w L D := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, (hd.append (.refl _)).trans h1, h2.imp_right fun ⟨h3, h4⟩ ↦ ⟨h3, hK _ _ _ (hd.append (.refl _)) h4⟩⟩

theorem EndOn.first {w : MachineState} (hK : ∀ w e C, K w e L C → K' w e L C) (h : EndOn G k K w L C) : EndOnOf firstLeg G k K' w L C :=
  leg_first h fun _ ⟨h1, h2⟩ ↦ ⟨h1, hK _ _ _ h2⟩

/-- **The same with each leg up to its first stop.** -/
theorem CutsFills.first {Win : MachineData → Prop} {Ks : MachineData → MachineData → Prop} {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop}
    {Stp : MachineState → Prop} (hK : ∀ w e C, K w e L C → K' w e L C) (h : CutsFills G k Win Ks Call Done Stp K L D) : CutsFillsOf firstLeg G k Win Ks Call Done Stp K' L D :=
  leg_first h fun _ ⟨h1, h2⟩ ↦ ⟨h1, leg_first h2 fun _ ⟨h3, h4⟩ ↦ ⟨h3, FillsTo.first (fun _ h ↦ EndOn.first hK h) h4⟩⟩

theorem CutsFills.map {Win Win' : MachineData → Prop} {Ks Ks' : MachineData → MachineData → Prop} {Call Call' : Nat → MachineState → Prop} {Done Done' : Nat → MachineState → MachineState → Prop}
    {Stp Stp' : MachineState → Prop} (h : CutsFills G k Win Ks Call Done Stp K L D) (h0 : ∀ s, G s → G' s) (h1 : ∀ d, Win d → Win' d) (h2 : ∀ d d', Ks d d' → Ks' d d') (h3 : ∀ t c, Call t c → Call' t c)
    (h4 : ∀ t c r, Done t c r → Done' t c r) (h5 : ∀ s, Stp s → Stp' s) (h6 : ∀ w e L C, K w e L C → K' w e L C) : CutsFills G' k Win' Ks' Call' Done' Stp' K' L D := by
  obtain ⟨w, k1, k2⟩ := h
  refine ⟨w, k1, k2.imp (h0 _) fun ⟨⟨k3, k4⟩, j, k5, k6⟩ ↦ ⟨⟨k3, h1 _ k4⟩, j, k5, k6.imp (h0 _) fun ⟨⟨k7, k8⟩, k9⟩ ↦ ⟨⟨k7, h2 _ _ k8⟩, FillsTo.map h3 h4 h5 (fun C h ↦ ?_) k9⟩⟩⟩
  obtain ⟨e, j1, j2⟩ := h
  exact ⟨e, j1, j2.imp (h0 _) fun ⟨j3, j4⟩ ↦ ⟨j3, h6 _ _ _ _ j4⟩⟩

section
variable {Stp : MachineState → Prop} {rt₀ rt : Runtime} {S Sr Sp Sf Sd S2 Sm : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {cd kR kL kLin kc km κ off : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {w : MachineState}

/-- **From the end of the tables' loop (2126) to 2656**, from a start with a pool. -/
theorem end_2126_in {μ : ChainKind} [StopOk Stp a] (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) {Q : BitVec 64 × BitVec 64}
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt Q e.data →
      CanIn μ b C e (fun L ↦ K w e L (C ++ [e]))) {st : MachineState}
    (hA : ∃ g, AtT cd m0 c2126 (S4.PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) S4.noS) g st) (hr : Runs Host.exe s0 st) : CanIn μ b C st (fun L ↦ EndOn G cd K w L (C ++ [st])) := by
  obtain ⟨g, hA⟩ := hA
  refine .next (back_run (Stp := Stp) hp hpM hpC h hd hbud hSd hSr hSm hfree hcpy hcpyM hκ (S4.back_of hA)) fun e he _ r ↦ ?_
  rcases he with he | ⟨h1, h2, h3⟩
  · exact .pure fun _ hL ↦ ⟨e, hL, .inl (hG e he (hr.trans r))⟩
  · exact (hend _ e (hr.trans r) h1 h2 h3).mono fun _ hL h ↦ ⟨e, hL, .inr ⟨h1, h⟩⟩

/-- `end_2126_in` for some path (`Can`). -/
theorem end_2126 [StopOk Stp a] (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) {Q : BitVec 64 × BitVec 64}
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt Q e.data →
      Can b C e (fun L ↦ K w e L (C ++ [e]))) {st : MachineState}
    (hA : ∃ g, AtT cd m0 c2126 (S4.PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) S4.noS) g st) (hr : Runs Host.exe s0 st) : Can b C st (fun L ↦ EndOn G cd K w L (C ++ [st])) :=
  end_2126_in (μ := .path) hG hp hpC hpM h hd hbud hSd hSr hSm hfree hcpy hcpyM hκ hend hA hr

/-- **From 2009 with a pool**: the six fills, then 2656; or `st` itself is a stop. -/
theorem chain_2009_in {μ : ChainKind} (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hst : StopOk Stp a) (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout)
    (hSf : Sf + 8 ≤ S) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (ho : sc.off = off) (hfs : FillsSpecOn rt Sf cell tb off Stp)
    (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb) {Q : BitVec 64 × BitVec 64}
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt Q e.data →
      CanIn μ b C e (fun L ↦ K w e L (C ++ [e]))) {st : MachineState} (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) (hr : Runs Host.exe s0 st) :
    CanIn μ b C st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (EndOn G cd K w L) 6 0 (C ++ [st])) :=
  S4.warm_order_to2009_in (P := fun L C ↦ EndOn G cd K w L C) hp h hst hSr hSf hfree hnc hSp hpad hτ ho hfs hP htb hL (by rw [hκ]; exact Nat.two_pow_pos κ) hx (fun _ {_ _} hd h ↦ h.anti hK hd)
    (fun _ _ hA hr ↦ end_2126_in hG hp hpC hpM h hd hbud hSd hSr hSm hfree hcpy hcpyM hκ hend hA hr) hr

/-- `chain_2009_in` for some path (`Can`). -/
theorem chain_2009 (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hst : StopOk Stp a) (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout)
    (hSf : Sf + 8 ≤ S) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (ho : sc.off = off) (hfs : FillsSpecOn rt Sf cell tb off Stp)
    (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb) {Q : BitVec 64 × BitVec 64}
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt Q e.data →
      Can b C e (fun L ↦ K w e L (C ++ [e]))) {st : MachineState} (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) (hr : Runs Host.exe s0 st) :
    Can b C st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (EndOn G cd K w L) 6 0 (C ++ [st])) :=
  chain_2009_in (μ := .path) hK hst hG hp hpC hpM h hL hd hbud hSd hSr hSm hfree hcpy hcpyM hκ hτ hSf hnc hSp hpad ho hfs hP htb hend hx hr

/-- **From 1856 with a pool**: the join of the lanes, the six fills, then 2656. -/
theorem chain_1856_in {μ : ChainKind} (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hst : StopOk Stp a) (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR) (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd)
    (hSj : Sd + 768 ≤ S) (hSd : Sd + drainFrame + 8 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout)
    (hSf : Sf + 8 ≤ S) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (ho : sc.off = off) (hfs : FillsSpecOn rt Sf cell tb off Stp)
    (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (hpl : 2 ≤ T → PoolPlaces σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g w)
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt (stackQ w.data) e.data →
      CanIn μ b C e (fun L ↦ K w e L (C ++ [e]))) (hr : Runs Host.exe s0 w) :
    (∃ σw, StateWindow rt S σ0 σw T pool wp cell tb sc a m0 w.data) ∧
    CanIn μ b C w (fun L ↦ ∃ j, C ++ [w] ++ [j] <+ L ∧ (G j ∨ (j.pc = Host.addrOf (cd + 2009) ∧ KsAt j.data.dmem (windowBase w.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList) ∧
      FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
        (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (EndOn G cd K w L) 6 0 (C ++ [w] ++ [j]))) := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨σw, W⟩ := state_window h hL hS8 hP hpl hA
  refine ⟨⟨σw, W⟩, .next (site_2009 (hs := hst) hp hpR hpL hpLin h hL hd hbud hS2 hSj hlin Lo hA) fun j hx _ r ↦ ?_⟩
  have h9 : At2009 none Stp (stackQ w.data) rt S σ0 T pool wp cell sc a cd tb m0 j := hx.imp id fun hx ↦ ⟨g, w, cut_stack hA, hx⟩
  have hr1 := hr.trans r
  rcases lanes_2009 h hL hS8 (by rw [hκ]; exact Nat.two_pow_pos κ) W h9 with h1 | ⟨h1, h2⟩
  · exact .pure fun _ hL ↦ ⟨j, hL, .inl (hG j h1 hr1)⟩
  exact (chain_2009_in (w := w) hK hst hG hp hpC hpM h hL hd (by omega) hSd hSr hSm hfree hcpy hcpyM hκ hτ hSf hnc hSp hpad ho hfs hP htb hend h9 hr1).mono fun _ hL h ↦
    ⟨j, hL, h.imp (fun h ↦ hG j h hr1) fun h ↦ ⟨⟨h1, h2⟩, h⟩⟩

/-- `chain_1856_in` for some path (`Can`). -/
theorem chain_1856 (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hst : StopOk Stp a) (hG : ∀ s, Stp s → Runs Host.exe s0 s → G s) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR) (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd)
    (hSj : Sd + 768 ≤ S) (hSd : Sd + drainFrame + 8 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout)
    (hSf : Sf + 8 ≤ S) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (ho : sc.off = off) (hfs : FillsSpecOn rt Sf cell tb off Stp)
    (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (hpl : 2 ≤ T → PoolPlaces σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g w)
    (hend : ∀ C e, Runs Host.exe s0 e → e.pc = Host.addrOf (cd + 2656) → BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 e.data → StackAt (stackQ w.data) e.data →
      Can b C e (fun L ↦ K w e L (C ++ [e]))) (hr : Runs Host.exe s0 w) :
    (∃ σw, StateWindow rt S σ0 σw T pool wp cell tb sc a m0 w.data) ∧
    Can b C w (fun L ↦ ∃ j, C ++ [w] ++ [j] <+ L ∧ (G j ∨ (j.pc = Host.addrOf (cd + 2009) ∧ KsAt j.data.dmem (windowBase w.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList) ∧
      FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
        (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (EndOn G cd K w L) 6 0 (C ++ [w] ++ [j]))) :=
  chain_1856_in (μ := .path) hK hst hG hp hpR hpL hpLin hpC hpM h hL hd hbud hS2 hSj hSd hlin Lo hSr hSm hfree hcpy hcpyM hκ hτ hSf hnc hSp hpad ho hfs hP hpl htb hA hend hr

end

section
variable {μ : ChainKind} {c : Cx} {Sr Ss Sd S2 Sm kt kj kR kL kLin kc km Sf Sp : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (I : c.Fills Sf Sp)
  (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hG : ∀ s, c.Stp s → Runs Host.exe s0 s → G s)
  (hend : ∀ w C e, Runs Host.exe s0 e → c.Window w.data → e.pc = Host.addrOf (c.cd + 2656) → c.Ended w.data e.data → CanIn μ b C e (fun L ↦ K w e L (C ++ [e])))

/-- **2656 with the pool at `p`, its workers at `wp`** (`Cx.Ended`). -/
@[expose] def Cx.EndedOn (c : Cx) (p wp : BitVec 64) (cut stop : MachineData) : Prop :=
  ∃ rt₀ σ1 T sc a1 m1, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ BuildPostRtTabs c.rt c.S σ1 T p wp c.cell c.tb sc proveBuildLoc a1 m1 stop ∧ StackAt (stackQ cut) stop

theorem Cx.EndedOn.ended {c : Cx} {p wp : BitVec 64} {cut stop : MachineData} (h : c.EndedOn p wp cut stop) : c.Ended cut stop :=
  let ⟨rt₀, σ1, T, sc, a1, m1, h⟩ := h; ⟨rt₀, σ1, T, p, wp, sc, a1, m1, h⟩

/-- **The pool at `p` is ready at 2656**, for the `n` threads detected. -/
theorem Cx.EndedOn.ready {c : Cx} {p wp : BitVec 64} {cut stop : MachineData} (h : c.EndedOn p wp cut stop) : ∃ σ' sc, PoolReady σ' c.n p wp c.cell sc stop.dmem := by
  obtain ⟨_, _, T, _, _, _, St, ⟨_, _, -, -, -, -, -, ⟨_, hD, -⟩, -⟩, -⟩ := h
  obtain rfl : T = c.n := St.count
  exact ⟨_, _, hD.2.2.1⟩

/-- **`K` at 2656, and the pool there is the one that the setup made**: its call `s` and its return `q` are named after `D0` and before 2656. -/
@[expose] def Cx.Made (c : Cx) (D0 : List MachineState) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (w e : MachineState) (L C : List MachineState) : Prop :=
  K w e L C ∧ ∃ s q r, SetupBack c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) s q r ∧ D0 ++ [s] ++ [q] ++ [e] <+ L ∧ c.EndedOn r.p r.wp w.data e.data

/-- `CutsFills` for a run with no pool at 118. -/
@[expose] def Cx.Chain (c : Cx) (Sf : Nat) (G : MachineState → Prop) (K : MachineState → MachineState → List MachineState → List MachineState → Prop) (s0 : MachineState) (L D : List MachineState) : Prop :=
  CutsFills G c.cd c.Window c.Lanes
    (fun t s ↦ (ColdCall c.Stp c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s ∨ WarmCall c.Stp c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s) ∧ Runs Host.exe s0 s)
    (fun t s r ↦ ColdDone c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s r ∨ WarmDone c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s r)
    (fun s ↦ c.Stp s ∧ Runs Host.exe s0 s) K L D

theorem CutsFills.anti {Win : MachineData → Prop} {Ks : MachineData → MachineData → Prop} {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop}
    {Stp : MachineState → Prop} (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hd : D <+ C) (h : CutsFills G k Win Ks Call Done Stp K L C) : CutsFills G k Win Ks Call Done Stp K L D := by
  obtain ⟨w, k1, k2⟩ := h
  have hd1 := hd.append (.refl [w])
  refine ⟨w, hd1.trans k1, k2.imp_right fun ⟨k3, j, k5, k6⟩ ↦ ⟨k3, j, (hd1.append (.refl _)).trans k5, k6.imp_right fun ⟨k7, k9⟩ ↦ ⟨k7, FillsTo.anti (fun hd h ↦ EndOn.anti hK hd h) (hd1.append (.refl _)) k9⟩⟩⟩

include E I hK hG

/-- **From 1552 with a pool**, whose place the end keeps. -/
theorem Cx.Env.chain1552_on_in {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (hend : ∀ w C e, Runs Host.exe s0 e → c.Window w.data → e.pc = Host.addrOf (c.cd + 2656) → c.EndedOn p wp w.data e.data → CanIn μ b C e (fun L ↦ K w e L (C ++ [e])))
    (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : CanIn μ b C s (fun L ↦ c.Chain Sf G K s0 L D) := by
  obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
  obtain ⟨κ, hκ⟩ := E.memLen
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  have hst := E.stopOk i
  obtain ⟨_, hA⟩ := hA
  refine .next (s3_run (Stp := c.Stp) E.code.main St.pre E.sr E.blockLanes hA) fun w h2 _ r2 ↦ ?_
  have hD1 := hD.trans (List.sublist_append_left C [s])
  have hr2 := hr.trans r2
  rcases h2 with ⟨g, hA⟩ | h2
  swap
  · exact .pure fun _ hL ↦ ⟨w, (hD1.append (.refl _)).trans hL, .inl (hG w h2 hr2)⟩
  have hwin : c.Window w.data := by
    obtain ⟨σw, W1⟩ := state_window St.pre hL E.start.eight W.placed W.places hA
    exact .inr ⟨rt₀, σ1, T, p, wp, sc, _, m1, σw, St, hL, W1⟩
  obtain ⟨-, h⟩ := chain_1856_in (b := b) (C := C ++ [s]) (S2 := S2) (Sm := Sm) (Sf := Sf) (Sp := Sp) (off := c.off) hK hst hG E.code.main E.code.run E.code.lanes E.code.linear E.code.counters E.code.memory St.pre hL
    (St.off.symm ▸ E.drain) E.budget E.claim E.job E.drainS E.linear (W.tbs.symm ▸ E.lone) E.sr E.sm E.free E.memcpy E.memcpyM (κ := κ) hκ E.taus I.sf I.columns I.sp I.padding St.off (I.warm.on _)
    W.placed W.places W.tbs hA (fun C e r h1 h2 h3 ↦ hend w C e r hwin h1 ⟨rt₀, σ1, T, sc, _, m1, St, h2, h3⟩) hr2
  refine h.mono fun L hL1 ⟨j, h1, h2⟩ ↦ CutsFills.anti hK hD1 ⟨w, hL1, .inr ⟨⟨hA.pc, hwin⟩, j, h1, h2.imp_right fun ⟨h3, h4⟩ ↦ ⟨h3, ?_⟩⟩⟩
  exact FillsTo.map (fun _ _ h ↦ ⟨.inr (h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩), h.2⟩) (fun _ _ _ h ↦ .inr (h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)) (fun _ h ↦ h) (fun _ h ↦ h) h4

include hend

/-- **From 1552 with a pool.** -/
theorem Cx.Env.chain1552_in {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : CanIn μ b C s (fun L ↦ c.Chain Sf G K s0 L D) :=
  E.chain1552_on_in I hK hG (fun w C e r h1 h2 h ↦ hend w C e r h1 h2 h.ended) St hL hA hD hr

omit E I hG hend in
/-- **What comes after the setup's return, in the chain**: the ends keep `K` and the pool's place, and the setup's two states are named before each of them. -/
private theorem Cx.made_of {D0 C D' : List MachineState} {s q : MachineState} {r : ProverAsm.Runtime.X64.DispSite.SetupRun} {L : List MachineState} {w : MachineState} (hb : SetupBack c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) s q r)
    (hC : D0 ++ [s] ++ [q] <+ C) (hD : D' <+ C) {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {Stp : MachineState → Prop} {n t : Nat}
    (h : FillsTo L Call Done Stp (EndOn G c.cd (fun w e L C ↦ K w e L C ∧ c.EndedOn r.p r.wp w.data e.data) w L) n t C) : FillsTo L Call Done Stp (EndOn G c.cd (c.Made D0 K) w L) n t D' :=
  FillsTo.anti (fun hd h ↦ EndOn.anti (fun _ _ _ {_ _} hd h ↦ ⟨hK _ _ _ hd h.1, h.2⟩) hd h) hD ((h.keep hC).map (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ ⟨⟨e, h1, h2⟩, hd⟩ ↦
    ⟨e, h1, h2.imp_right fun ⟨h3, h4, h5⟩ ↦ ⟨h3, h4, s, q, r, hb, (hd.append (.refl [e])).trans h1, h5⟩⟩)

omit E I hG hend in
/-- The same from 1552 on. -/
private theorem Cx.chain_made {D0 C D' : List MachineState} {s q : MachineState} {r : ProverAsm.Runtime.X64.DispSite.SetupRun} {L : List MachineState} (hb : SetupBack c.rt c.Si c.tb c.off c.n (Disp.PlAt c.tb c.off) s q r) (hC : D0 ++ [s] ++ [q] <+ C) (hD : D' <+ C)
    (h : c.Chain Sf G (fun w e L C ↦ K w e L C ∧ c.EndedOn r.p r.wp w.data e.data) s0 L C) : c.Chain Sf G (c.Made D0 K) s0 L D' := by
  obtain ⟨w, k1, k2⟩ := h
  refine ⟨w, (hD.append (.refl [w])).trans k1, k2.imp_right fun ⟨k3, j, k5, k6⟩ ↦ ⟨k3, j, ((hD.append (.refl _)).append (.refl _)).trans k5, k6.imp_right fun ⟨k7, k9⟩ ↦ ⟨k7, ?_⟩⟩⟩
  exact Cx.made_of hK hb (hC.trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) ((hD.append (.refl _)).append (.refl _)) k9

/-- **From 118 with no pool and two threads or more**: the cuts at 1856 and 2009, the six fills, then 2656, **with the pool of the setup that ran on the way**: its call and its return are named after 118 and before 2656 (`Cx.Made`). `hfills`: the fills' contract with the setup's call named. -/
theorem Cx.Env.chain_made_in (hfills : ProverAsm.Layout.TableFill.ColdFillsSpecBy c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off) c.Stp) (H : c.Head Sr Ss) (hn2 : 2 ≤ c.n) (hr : Runs Host.exe s0 ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    CanIn μ b C ⟨c.m0, Host.addrOf (c.cd + 118)⟩ (fun L ↦ c.Chain Sf G (c.Made (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩]) K) s0 L (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩])) := by
  have hcl := E.claim
  have hbu := E.budget
  have h8 := E.si8
  have hsi := E.si
  obtain ⟨κ, hκ⟩ := E.memLen
  generalize hD0 : C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩] = D0
  have hM : ∀ w e L {C D}, D <+ C → c.Made D0 K w e L C → c.Made D0 K w e L D := fun _ _ _ {_ _} hd h ↦ ⟨hK _ _ _ hd h.1, h.2⟩
  -- with a pool: the end for the pool at `r`
  have hKr : ∀ {p wp : BitVec 64}, ∀ w e L {C D}, D <+ C → K w e L C ∧ c.EndedOn p wp w.data e.data → K w e L D ∧ c.EndedOn p wp w.data e.data := fun {_ _} _ _ _ {_ _} hd h ↦ ⟨hK _ _ _ hd h.1, h.2⟩
  have hendr : ∀ {p wp : BitVec 64}, ∀ w C e, Runs Host.exe s0 e → c.Window w.data → e.pc = Host.addrOf (c.cd + 2656) → c.EndedOn p wp w.data e.data → CanIn μ b C e (fun L ↦ K w e L (C ++ [e]) ∧ c.EndedOn p wp w.data e.data) :=
    fun w C e r h1 h2 h ↦ (hend w C e r h1 h2 h.ended).mono fun _ _ hk ↦ ⟨hk, h⟩
  have stop : ∀ {C' : List MachineState} {q : MachineState}, D0 <+ C' → c.Stp q → Runs Host.exe s0 q → CanIn μ b C' q (fun L ↦ c.Chain Sf G (c.Made D0 K) s0 L D0) := fun hd h r ↦
    .pure fun _ hL ↦ ⟨_, (hd.append (.refl _)).trans hL, .inl (hG _ h r)⟩
  refine .namedCall (E.first_call H) (fun s hs r1 ↦ ?_) (fun _ _ hq r ↦ stop (by rw [← hD0]; exact List.sublist_append_left _ _) hq (hr.trans r)) fun _ _ r s hb hs r1 ↦ ?_
  all_goals rw [hD0]; replace r1 := hr.trans r1
  -- D1 set the pool up
  swap
  · rcases hs with (⟨h, -⟩ | ⟨-, _, _, _, ho, hs⟩) | hs
    · cases h
    · cases ho
      obtain ⟨rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K1, W, rfl, rfl, g, hA⟩ := hs
      have St : c.Started rt₀ σ1 c.n r.p r.wp sc (onFoot c.a m1) m1 := ⟨e2, e3, by rw [e1]; rfl, ⟨_, .inl rfl⟩, W.buildPre, by rw [← W.tbs, e1]; rfl, rfl,
        ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb), fun _ ↦ W.line_live (by rw [e1]; rfl), W, K1⟩⟩
      exact .next (D2.d2_run E.code.main E.code.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain) (by omega) E.drainS hA) fun s1 h1 _ r2 ↦
        (E.chain1552_on_in I hKr hG hendr St E.held h1 (.refl _) (r1.trans r2)).mono fun _ _ h ↦ Cx.chain_made hK hb (List.sublist_append_left _ _)
          (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) h
    · exact stop ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)) hs r1
  rcases hs with (⟨-, hs⟩ | ⟨-, _, _, _, ho, -⟩) | hs
  rotate_left
  · cases ho
  · exact stop (.refl _) hs r1
  have hD1 : D0 <+ D0 ++ [s] := List.sublist_append_left _ _
  refine .namedCall (E.coldArm_call hs) (fun w he r2 ↦ ?_) (fun _ _ hq r ↦ stop (hD1.trans (List.sublist_append_left _ _)) hq (r1.trans r)) fun s' bk r w hb he r2 ↦ ?_
  all_goals replace r2 := r1.trans r2
  -- D2 set the pool up
  swap
  · have hD2 : D0 ++ [s'] ++ [bk] <+ D0 ++ [s] ++ [s'] ++ [bk] := (hD1.append (.refl _)).append (.refl _)
    have hD3 : D0 <+ D0 ++ [s] ++ [s'] ++ [bk] := (hD1.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    rcases he with he | ⟨h, -⟩ | ⟨_, _, _, ho, hpc, hn2, g, d, h0, hT, En⟩
    · exact stop hD3 he r2
    · cases h
    cases ho
    obtain ⟨m1, N, W, K1⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast E.start.buildPre) En hn2 (by omega) hsi
    exact .next (D2.d2_warm E.code.main E.code.padTail N rfl hT h0 hpc E.drain (by omega) E.drainS) fun s1 h1 _ r3 ↦
      (E.chain1552_on_in I hKr hG hendr ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
        ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb), fun _ ↦ W.line_live rfl, W, K1⟩⟩ E.held h1 (.refl _) (r2.trans r3)).mono fun _ _ h ↦
        Cx.chain_made hK hb (hD2.trans (List.sublist_append_left _ _)) (hD3.trans (List.sublist_append_left _ _)) h
  rcases he with he | ⟨-, he⟩ | ⟨_, _, _, ho, -⟩
  rotate_left 2
  · cases ho
  · exact stop hD1 he r2
  -- 1856 with no pool
  have hwin : c.Window w.data := .inl (E.coldWin he)
  have hpc : w.pc = Host.addrOf (c.cd + 1856) := by
    obtain ⟨_, hA⟩ := he
    exact hA.pc
  have hDw : D0 ++ [w] <+ D0 ++ [s] ++ [w] := hD1.append (.refl _)
  -- the chain from the join `j` on, whatever is named between the window and it
  have wrap : ∀ {C' : List MachineState} {j : MachineState} {L : List MachineState}, D0 ++ [w] <+ C' → C' ++ [j] <+ L → (G j ∨ (j.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes w.data j.data) ∧
      FillsTo L (fun t s ↦ (ColdCall c.Stp c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s ∨ WarmCall c.Stp c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s) ∧ Runs Host.exe s0 s)
        (fun t s r ↦ ColdDone c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s r ∨ WarmDone c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s r)
        (fun s ↦ c.Stp s ∧ Runs Host.exe s0 s) (EndOn G c.cd (c.Made D0 K) w L) 6 0 (D0 ++ [w] ++ [j])) → c.Chain Sf G (c.Made D0 K) s0 L D0 := fun hd hL h ↦
    ⟨w, (hd.trans (List.sublist_append_left _ _)).trans hL, .inr ⟨⟨hpc, hwin⟩, _, (hd.append (.refl _)).trans hL, h⟩⟩
  refine .namedCall (E.run1856_call he) (fun j h2 r3 ↦ ?_) (fun _ _ hq r ↦ stop ((hD1.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) hq (r2.trans r)) fun s' bk r j hb h2 r3 ↦ ?_
  all_goals replace r3 := r2.trans r3
  -- `run`'s dispatch (D3) set the pool up
  swap
  · have hD2 : D0 ++ [s'] ++ [bk] <+ D0 ++ [s] ++ [w] ++ [s'] ++ [bk] := ((hD1.trans (List.sublist_append_left _ _)).append (.refl _)).append (.refl _)
    have hDw' : D0 ++ [w] <+ D0 ++ [s] ++ [w] ++ [s'] ++ [bk] := (hDw.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    rcases h2 with h2 | ⟨h3, h4, ⟨h, -⟩ | ⟨_, _, _, ho, rt₀, σ1, T, sc, a1, m1, g, s1, St, hL, hQ, J⟩⟩
    · exact .pure fun _ hL ↦ wrap hDw' hL (.inl (hG j h2 r3))
    · cases h
    cases ho
    obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
    obtain ⟨i, rfl | rfl⟩ := St.args
    swap
    · exact absurd rfl hL
    exact (chain_2009_in (w := w) (Q := stackQ w.data) (Sf := Sf) (Sp := Sp) (off := c.off) hKr (E.stopOk i) hG E.code.main E.code.counters E.code.memory St.pre hL (St.off.symm ▸ E.drain) (by omega) E.drainS E.sr E.sm
      E.free E.memcpy E.memcpyM (κ := κ) hκ E.taus I.sf I.columns I.sp I.padding St.off (I.warm.on _) W.placed W.tbs
      (fun C e r' k1 k2 k3 ↦ hendr (p := r.p) (wp := r.wp) w C e r' hwin k1 ⟨rt₀, σ1, T, sc, _, m1, St, k2, k3⟩) (.inr ⟨g, s1, hQ, J⟩) r3).mono fun _ hL h ↦ wrap hDw' hL
        (h.imp (fun h ↦ hG j h r3) fun h ↦ ⟨⟨h3, h4⟩, FillsTo.map (fun _ _ h ↦ ⟨.inr (h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩), h.2⟩)
          (fun _ _ _ h ↦ .inr (h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)) (fun _ h ↦ h) (fun _ h ↦ h) (Cx.made_of hK hb (hD2.trans (List.sublist_append_left _ _)) (hDw'.append (.refl _)) h)⟩)
  rcases h2 with h2 | ⟨h3, h4, ⟨-, g, hQ, J⟩ | ⟨_, _, _, ho, -⟩⟩
  · exact .pure fun _ hL ↦ wrap hDw hL (.inl (hG j h2 r3))
  swap
  · cases ho
  -- a fill sets the pool up
  have C0 : S4.ColdIn c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a c.n c.pool c.wp0 c.line c.m0 := ⟨E.start, E.cold, E.link, E.reads, E.threads⟩
  refine (C0.order_by2009_in (Q := stackQ w.data) (P := fun L C ↦ EndOn G c.cd (c.Made D0 K) w L C) (D0 := D0) (Pm := fun p wp L C ↦ EndOn G c.cd (fun w e L C ↦ K w e L C ∧ c.EndedOn p wp w.data e.data) w L C)
    E.code.main (E.stopOk _) I.sf E.taus E.sr E.free I.columns I.sp I.padding (by rw [hκ]; exact Nat.two_pow_pos κ) I.cold I.warm (.of_call hfills) hn2 (fun _ {_ _} hd h ↦ h.anti hM hd) (fun _ _ _ {_ _} hd h ↦ h.anti hKr hd) ?_
    (fun p wp D' st h hr ↦ ?_) E.held (.inr ⟨g, w, hQ, J⟩) ((hD1.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) r3).mono fun _ hL h ↦
      wrap hDw hL (h.imp (fun h ↦ hG j h r3) fun h ↦ ⟨⟨h3, h4⟩, FillsTo.anti (fun hd h ↦ EndOn.anti hM hd h) (hDw.append (.refl _)) h⟩)
  · rintro _ _ _ _ _ ⟨s', bk, r, hb, h1, rfl, rfl⟩ h2 ⟨e, k1, k2⟩
    exact ⟨e, k1, k2.imp_right fun ⟨k3, k4, k5⟩ ↦ ⟨k3, k4, s', bk, r, hb, ((h1.trans h2).append (.refl [e])).trans k1, k5⟩⟩
  obtain ⟨_, rt₀, σn, _, _, sc, m1, h1, h3, h4, K1, W, rfl, rfl, hA⟩ := h
  have : StopOk c.Stp (onFoot c.a.freeLanes m1) := S4.stopOk_freed (E.stopOk c.a.inputs)
  have ho : sc.off = c.off := by rw [h1]; rfl
  exact end_2126_in (Stp := c.Stp) (Q := stackQ w.data) hG E.code.main E.code.counters E.code.memory W.buildPre (ho.symm ▸ E.drain) (by omega) E.drainS E.sr E.sm E.free E.memcpy E.memcpyM (κ := κ) hκ
    (fun C e r k1 k2 k3 ↦ hendr w C e r hwin k1 ⟨rt₀, σn, c.n, sc, _, m1, ⟨h3, h4, ho, ⟨_, .inr rfl⟩, W.buildPre, by rw [← W.tbs, h1]; rfl, rfl,
      ⟨_, _, .inr rfl, ⟨_, rfl⟩, fun b hb ↦ (List.mem_cons.mp hb).imp_right freed1_taken, fun ha ↦ absurd (congrArg BuildArgs.blocksBuf ha).symm E.held, W, K1⟩⟩, k2, k3⟩) hA hr


/-- **From 118 with no pool and two threads or more**: the cuts at 1856 and 2009, the six fills, then 2656. -/
theorem Cx.Env.chain_in (H : c.Head Sr Ss) (hn2 : 2 ≤ c.n) (hr : Runs Host.exe s0 ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    CanIn μ b C ⟨c.m0, Host.addrOf (c.cd + 118)⟩ (fun L ↦ c.Chain Sf G K s0 L (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩])) := by
  have hcl := E.claim
  have hbu := E.budget
  have h8 := E.si8
  have hsi := E.si
  refine .next (E.first H) fun s hs _ r1 ↦ ?_
  replace r1 := hr.trans r1
  have hD1 := List.sublist_append_left (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩]) [s]
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · refine .next (E.coldArm s hs) fun w he _ r2 ↦ ?_
    replace r2 := r1.trans r2
    have hD2 := hD1.trans (List.sublist_append_left _ [w])
    rcases he with he | he | he
    · exact .pure fun _ hL ↦ ⟨w, (hD1.append (.refl _)).trans hL, .inl (hG w he r2)⟩
    · have hwin : c.Window w.data := .inl (E.coldWin he)
      have hpc : w.pc = Host.addrOf (c.cd + 1856) := by
        obtain ⟨_, hA⟩ := he
        exact hA.pc
      refine .next (E.run1856 he) fun j h2 _ r3 ↦ ?_
      replace r3 := r2.trans r3
      -- what is after the join goes into the chain
      have go : CanIn μ b (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩] ++ [s] ++ [w]) j (fun L ↦ G j ∨ (j.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes w.data j.data) ∧
          FillsTo L (fun t s ↦ (ColdCall c.Stp c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s ∨ WarmCall c.Stp c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s) ∧ Runs Host.exe s0 s)
            (fun t s r ↦ ColdDone c.rt Sf c.Si c.cell c.tb c.off (c.cd + 2113) c.a t c.n s r ∨ WarmDone c.rt Sf c.cell c.tb c.off (c.cd + 2113) c.a t s r)
            (fun s ↦ c.Stp s ∧ Runs Host.exe s0 s) (EndOn G c.cd K w L) 6 0 (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩] ++ [s] ++ [w] ++ [j])) := by
        obtain ⟨κ, hκ⟩ := E.memLen
        rcases h2 with h2 | ⟨h3, h4, ⟨g, hQ, J⟩ | ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, s1, St, hL, hQ, J⟩⟩
        · exact .pure fun _ _ ↦ .inl (hG j h2 r3)
        · have C0 : S4.ColdIn c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a c.n c.pool c.wp0 c.line c.m0 := ⟨E.start, E.cold, E.link, E.reads, E.threads⟩
          refine (C0.order_to2009_in (Q := stackQ w.data) (P := fun L C ↦ EndOn G c.cd K w L C) E.code.main (E.stopOk _) I.sf E.taus E.sr E.free I.columns I.sp I.padding
            (by rw [hκ]; exact Nat.two_pow_pos κ) I.cold I.warm hn2 (fun _ {_ _} hd h ↦ h.anti hK hd) (fun D' st h hr ↦ ?_) E.held (.inr ⟨g, w, hQ, J⟩) r3).mono fun _ _ h ↦
              h.imp (fun h ↦ hG j h r3) fun h ↦ ⟨⟨h3, h4⟩, h⟩
          obtain ⟨line, rt₀, σn, p, wp, sc, m1, h1, h3, h4, K1, W, hA⟩ := h
          have : StopOk c.Stp (onFoot c.a.freeLanes m1) := S4.stopOk_freed (E.stopOk c.a.inputs)
          have ho : sc.off = c.off := by rw [h1]; rfl
          exact end_2126_in (Stp := c.Stp) (Q := stackQ w.data) hG E.code.main E.code.counters E.code.memory W.buildPre (ho.symm ▸ E.drain) (by omega) E.drainS E.sr E.sm E.free E.memcpy E.memcpyM (κ := κ) hκ
            (fun C e r k1 k2 k3 ↦ hend w C e r hwin k1 ⟨rt₀, σn, c.n, p, wp, sc, _, m1, ⟨h3, h4, ho, ⟨_, .inr rfl⟩, W.buildPre, by rw [← W.tbs, h1]; rfl, rfl,
              ⟨_, _, .inr rfl, ⟨_, rfl⟩, fun b hb ↦ (List.mem_cons.mp hb).imp_right freed1_taken, fun ha ↦ absurd (congrArg BuildArgs.blocksBuf ha).symm E.held, W, K1⟩⟩, k2, k3⟩) hA hr
        · obtain ⟨_, _, -, -, -, -, W, -⟩ := St.kept
          obtain ⟨i, rfl | rfl⟩ := St.args
          swap
          · exact absurd rfl hL
          exact (chain_2009_in (w := w) (Q := stackQ w.data) (Sf := Sf) (Sp := Sp) (off := c.off) hK (E.stopOk i) hG E.code.main E.code.counters E.code.memory St.pre hL (St.off.symm ▸ E.drain) (by omega) E.drainS E.sr E.sm
            E.free E.memcpy E.memcpyM (κ := κ) hκ E.taus I.sf I.columns I.sp I.padding St.off (I.warm.on _) W.placed W.tbs
            (fun C e r k1 k2 k3 ↦ hend w C e r hwin k1 ⟨rt₀, σ1, T, p, wp, sc, _, m1, St, k2, k3⟩) (.inr ⟨g, s1, hQ, J⟩) r3).mono fun _ _ h ↦
              h.imp (fun h ↦ hG j h r3) fun h ↦ ⟨⟨h3, h4⟩, FillsTo.map (fun _ _ h ↦ ⟨.inr (h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩), h.2⟩)
                (fun _ _ _ h ↦ .inr (h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)) (fun _ h ↦ h) (fun _ h ↦ h) h⟩
      exact go.mono fun L hL h ↦ CutsFills.anti hK hD1 ⟨w, (List.sublist_append_left _ _).trans hL, .inr ⟨⟨hpc, hwin⟩, j, hL, h⟩⟩
    · obtain ⟨hpc, hn2, g, d, σ, m, σ', p, wp', h0, hT, En⟩ := he
      obtain ⟨m1, N, W, K1⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast E.start.buildPre) En hn2 (by omega) hsi
      exact .next (D2.d2_warm E.code.main E.code.padTail N rfl hT h0 hpc E.drain (by omega) E.drainS) fun s1 h1 _ r3 ↦
        E.chain1552_in I hK hG hend ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
          ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
            fun _ ↦ W.line_live rfl, W, K1⟩⟩ E.held h1 hD2 (r2.trans r3)
  · obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, -, -, -, hA⟩ := Cx.warm1038 E.held hs
    exact .next (D2.d2_run E.code.main E.code.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain) (by omega) E.drainS hA) fun s1 h1 _ r2 ↦
      E.chain1552_in I hK hG hend St hL h1 hD1 (r1.trans r2)
  · exact .pure fun _ hL ↦ ⟨s, hL, .inl (hG s hs r1)⟩

end

section
variable {c : Cx} {Sr Ss Sd S2 Sm kt kj kR kL kLin kc km Sf Sp : Nat} (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (I : c.Fills Sf Sp)
  (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (hG : ∀ s, c.Stp s → Runs Host.exe s0 s → G s)
  (hend : ∀ w C e, Runs Host.exe s0 e → c.Window w.data → e.pc = Host.addrOf (c.cd + 2656) → c.Ended w.data e.data → Can b C e (fun L ↦ K w e L (C ++ [e])))

include E I hK hG hend

/-- `chain1552_in` for some path (`Can`). -/
theorem Cx.Env.chain1552 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs} {m1 : MachineData}
    {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) (hD : D <+ C) (hr : Runs Host.exe s0 s) : Can b C s (fun L ↦ c.Chain Sf G K s0 L D) :=
  Cx.Env.chain1552_in (μ := .path) E I hK hG hend St hL hA hD hr

/-- `chain_in` for some path (`Can`). -/
theorem Cx.Env.chain (H : c.Head Sr Ss) (hn2 : 2 ≤ c.n) (hr : Runs Host.exe s0 ⟨c.m0, Host.addrOf (c.cd + 118)⟩) :
    Can b C ⟨c.m0, Host.addrOf (c.cd + 118)⟩ (fun L ↦ c.Chain Sf G K s0 L (C ++ [⟨c.m0, Host.addrOf (c.cd + 118)⟩])) :=
  Cx.Env.chain_in (μ := .path) E I hK hG hend H hn2 hr

end

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **From 118 with a pool, or with one thread**: the cuts at 1856 and 2009, the six fills, then 2656; the only stop is a failed allocation. -/
theorem WarmStart.chain_in {μ : ChainKind} (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn)
    (hend : ∀ w C e, (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m w.data) → e.pc = Host.addrOf (cd + 2656) →
      BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m e.data → StackAt (stackQ w.data) e.data → CanIn μ b C e (fun L ↦ K w e L (C ++ [e]))) :
    CanIn μ b C ⟨m, Host.addrOf (cd + 118)⟩ (fun L ↦ CutsFills FailStop cd (fun d ↦ ∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m d)
      (fun d d' ↦ KsAt d'.dmem (windowBase d) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList)
      (WarmCall FailStop (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a) (WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a)
      FailStop K L (C ++ [⟨m, Host.addrOf (cd + 118)⟩])) := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hf' : StopFacts ((onFoot a m).mappedIn m.dmem) := ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  have hst : StopOk FailStop ((onFoot a m).mappedIn m.dmem) := StopOk.failStop hf'
  have hτ : TausFit a.layout := by
    have h := F.admitted
    rw [F.layout] at h ⊢
    exact tausFit_of_layoutOf h
  obtain ⟨κ1, hκ⟩ := hf.memLen
  have hP := F.placed
  have h := buildPre_hole F.eight F.buildPre
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have h0 := B.pad
  have h1 := B.budget
  have h2 := B.claim
  have h3 := B.fillD
  have h4 := B.fillL
  have I := coldCx_fills (n := 1) (cd := cd) (σ := σ) (pool := pool) (wp := wp) (line := sc.lines 0) (prog := prog) (img := img) (steps := steps) (a := a) (m := m) B hfc
  refine .next (build_cut h hf' hcode.main hcode.gPowers hcode.padTail hpA hcs B.pad (malloc_hole B.malloc) (calloc_hole B.calloc) (realloc_hole B.realloc) (posix_memalign_hole B.aligned)
    (free_hole B.free) (memset_hole B.memset) (tls_get_addr_hole B.tls) B.plt (by rw [F.offEq]; exact drainSpec_hole B.drain) (by show rt.budget + _ ≤ _; omega) (by omega)) fun w hx _ r1 ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  swap
  · exact .pure fun _ hL ↦ ⟨w, hL, .inl hx⟩
  have hwin : ∃ σw, StateWindow (holeRt rt m.dmem) S (withHole σ m.dmem) σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc ((onFoot a m).mappedIn m.dmem) m w.data :=
    state_window h hL F.eight ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩
      (fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩) hA
  have hwin' : ∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m w.data := hwin.elim fun _ h ↦ window_unhole h
  obtain ⟨-, hc⟩ := chain_1856_in (b := b) (rt := holeRt rt m.dmem) (s0 := ⟨m, Host.addrOf (cd + 118)⟩) (G := FailStop) (Stp := FailStop) (C := C ++ [⟨m, Host.addrOf (cd + 118)⟩]) (S2 := S2) (Sr := Sr) (Sm := Sm) (Sf := S - 8) (Sp := Sr + 512) (off := off) hK hst (fun _ h _ ↦ h)
    hcode.main hcode.run hcode.lanes hcode.linear hcode.counters hcode.memory h hL
    (by rw [F.offEq]; exact drainSpec_hole B.drain) h1 h2 (by omega) (by omega) B.linear (loneLib_hole (F.tbs.symm ▸ B.lone)) (by omega) B.copyM (free_hole B.free) (memcpy_hole B.memcpy) (memcpy_hole B.memcpyM) (κ := κ1) hκ hτ
    I.sf I.columns I.sp I.padding F.offEq (I.warm.on _) ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩
    (fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩) F.tbs hA (fun C e _ k1 k2 k3 ↦ hend w C e hwin' k1 (buildPost_unhole k2) k3) r1
  refine hc.mono fun L hL1 ⟨j, k1, k2⟩ ↦ ⟨w, hL1, .inr ⟨⟨hA.pc, hwin'⟩, j, k1, k2.imp_right fun ⟨k3, k4⟩ ↦ ⟨k3, ?_⟩⟩⟩
  exact FillsTo.map (fun _ _ h ↦ h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩) (fun _ _ _ h ↦ h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩) (fun _ h ↦ h.1) (fun _ h ↦ h) k4

/-- `chain_in` for some path (`Can`). -/
theorem WarmStart.chain (hK : ∀ w e L {C D}, D <+ C → K w e L C → K w e L D) (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn)
    (hend : ∀ w C e, (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m w.data) → e.pc = Host.addrOf (cd + 2656) →
      BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m e.data → StackAt (stackQ w.data) e.data → Can b C e (fun L ↦ K w e L (C ++ [e]))) :
    Can b C ⟨m, Host.addrOf (cd + 118)⟩ (fun L ↦ CutsFills FailStop cd (fun d ↦ ∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m d)
      (fun d d' ↦ KsAt d'.dmem (windowBase d) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList)
      (WarmCall FailStop (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a) (WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a)
      FailStop K L (C ++ [⟨m, Host.addrOf (cd + 118)⟩])) :=
  WarmStart.chain_in (μ := .path) hK F hL hspan B hcode hpA hfc hcs hend

end

end

#guard_axioms Cx.Env.chain
#guard_axioms Cx.Env.chain_in
#guard_axioms WarmStart.chain
#guard_axioms WarmStart.chain_in

end ProverAsm.Contract.Prove.EntryImage
