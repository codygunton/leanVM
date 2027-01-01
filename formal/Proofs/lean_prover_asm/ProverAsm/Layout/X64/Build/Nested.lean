module

public import ProverAsm.Layout.X64.Build.Back.Release2624
public import ProverAsm.Layout.X64.Build.Run
public import ProverAsm.Layout.X64.Build.S4.Entry
public import ProverAsm.Layout.X64.Build.S4.Start
public import ProverAsm.Layout.X64.Build.Back.StateWindow
import ProverAsm.Heavy

/-!
# The build from 1856 on, with its cuts kept (x86-64)

`nested_run`: from the cut at 1856 the machine reaches 2009 with the KECCAK steps' lanes in the window of 1856, and from
there 2656 with the build's result, whose committed stack is the buffer of 1856 with its length (`StackAt`); or a stop.

**Open.** `FillsRun` is a premise.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

public section

variable [Host] {rt₀ rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ0 σw : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {cd kR kL kLin kc km κ : Nat} {m0 : MachineData} {g : Nat → BitVec 64}
  {s st : MachineState}

/-- The committed stack's length and address at 1856, as the frame holds them. -/
def stackQ (m : MachineData) : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 (frameWord m 904), stackBuf m)

/-- They are the cut's ghosts. -/
theorem cut_stack {cold : Option Nat} (hA : AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s) :
    (g 94, g 95) = stackQ s.data := by
  have hrsp : rspOf s.data = rspOf m0 := rsp_cut hA rfl rfl
  have r0 : (c1856.envAt cd g s.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl s.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, 8 ≤ c → (⟨0, c, 8, v⟩ : Write) ∈ c1856.words →
      v.eval (c1856.envAt cd g s.data) = x → BitVec.ofNat 64 (frameWord s.data (c - 8)) = x := fun {c v x} hc hw hv ↦ by
    have := D1.word_at hA hw r0 hv
    rw [Fragment.fragBase_add m0 hc, ← hrsp] at this
    rw [show frameWord s.data (c - 8) = x.toNat from this.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact Prod.ext (wd (c := 912) (v := .var 94) (by decide) (by decide +kernel) rfl).symm
    (wd (c := 456) (v := .var 95) (by decide) (by decide +kernel) rfl).symm

/-- **The window of `q_keccak` in the committed stack** at 1856, as the frame holds the two: the window that
`split_stack` gives, of
`2 ^ rowsLog a` rows. -/
@[expose] def StackWin (a : BuildArgs) (m : MachineData) : Prop :=
  stepsOf a = 2 ^ rowsLog a ∧ ∃ b wins, splitStack (bufs0 (stackQ m).1.toNat
      (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧
    windowBase m = (stackQ m).2 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off)

theorem cut_window {cold : Option Nat} (hA : AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s) :
    StackWin a s.data := by
  have hQ := cut_stack hA
  have hrsp : rspOf s.data = rspOf m0 := rsp_cut hA rfl rfl
  have r0 : (c1856.envAt cd g s.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl s.data
  have e : windowBase s.data = g 204 := by
    have := D1.word_at hA (r := 0) (o := 1688) (v := .var 204) (by decide +kernel) r0 rfl
    rw [Fragment.fragBase_add m0 (by decide), ← hrsp] at this
    unfold windowBase
    rw [show frameWord s.data 1680 = (g 204).toNat from this.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨L, hR, hx⟩ := hA.p
  have hV : ∃ X, PV cold rt S σ0 T pool wp cell sc a cd tb m0 X g s.data := hx.elim (fun hx ↦ ⟨_, hx.2.2⟩) fun hx ↦ ⟨_,
      hx.2.2⟩
  obtain ⟨X, -, b, wins, w1, -, -, w4, -⟩ := hV
  obtain rfl := hR.log
  refine ⟨hR.steps, b, wins, ?_, ?_⟩
  · rw [← hQ]
    exact w1
  · rw [e, w4, ← hQ]

/-- **The lanes at 2009**, in the window of the cut `m` at 1856 whose committed stack is that of the facts. -/
theorem lanes_at {Stp : MachineState → Prop} {cold : Option Nat} {m : MachineData}
    (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hS8 : 8 ≤ S)
    (hmem : 0 < a.mem.len) (W : StackWin a m)
    (hx : At2009 cold Stp (stackQ m) rt S σ0 T pool wp cell sc a cd tb m0 st) :
    Stp st ∨ st.pc = Host.addrOf (cd + 2009) ∧
      KsAt st.data.dmem (windowBase m) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList := by
  rcases S4.start_at h hL hS8 hmem hx with hx | ⟨g', hB⟩
  · exact .inl hx
  refine .inr ⟨hB.pc, ?_⟩
  obtain ⟨wins, bP, l, ba, σ, H, -⟩ := id hB.p
  have hk := S4.lanes_ks H
  obtain ⟨b0, h1, -⟩ := H.link.ex
  obtain ⟨hst, b, wins', w1, e⟩ := W
  have e94 : g' 94 = (stackQ m).1 := congrArg Prod.fst H.sbuf
  have e95 : g' 95 = (stackQ m).2 := congrArg Prod.snd H.sbuf
  rw [e94] at h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (w1.symm.trans h1))
  rwa [H.states, e95, ← e, hst] at hk

/-- **The lanes at 2009** are in the window of 1856. -/
theorem lanes_2009 {Stp : MachineState → Prop} (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hL : a.LanesHeld) (hS8 : 8 ≤ S)
    (hmem : 0 < a.mem.len) (W : StateWindow rt S σ0 σw T pool wp cell tb sc a m0 s.data)
    (hx : At2009 none Stp (stackQ s.data) rt S σ0 T pool wp cell sc a cd tb m0 st) :
    Stp st ∨ st.pc = Host.addrOf (cd + 2009) ∧
      KsAt st.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList := by
  rcases S4.start_at h hL hS8 hmem hx with hx | ⟨g', hB⟩
  · exact .inl hx
  refine .inr ⟨hB.pc, ?_⟩
  obtain ⟨wins, bP, l, ba, σ, H, -⟩ := id hB.p
  have hk := S4.lanes_ks H
  obtain ⟨b0, h1, -⟩ := H.link.ex
  obtain ⟨P, hP, hb, -⟩ := W.column
  have hw := split_placed (c := qkeccak) h1 hP
  have e95 : g' 95 = stackBuf s.data := congrArg Prod.snd H.sbuf
  have e : g' 204 = windowBase s.data := by
    rw [H.states, show (5 : Nat) = qkeccak from rfl, hw, e95, hb]
  have hst : stepsOf a = 2 ^ rowsLog a := congrArg (2 ^ ·) W.height
  rwa [e, hst] at hk

/-- **2009 to 2656, with the cut at 2624 kept**: the tables' fills, the counters, the memory and the release, or a stop
in `Stp`. The committed stack of the cut at 1856 is `Q`. -/
theorem run_2009 {Stp : MachineState → Prop} [StopOk Stp a] {Q : BitVec 64 × BitVec 64} (hp : PlacedBut 2656 code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSf : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm)
    (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout) (hfills : FillsRun Stp rt S cd T pool wp cell tb sc)
    (h9 : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) :
    Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧ Exec2624 rt S a Q mid.data ∧
      Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
        BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 stop.data ∧ StackAt Q stop.data) mid)) st := by
  refine (hfills rt₀ Q σ0 a m0 st ⟨κ, hκ⟩ hτ inferInstance hL h h9).bind fun s2 h3 ↦ ?_
  rcases h3 with h3 | ⟨g2, h3⟩
  · exact .done _ (.inl h3)
  · exact (back_2624 hp hpM hpC h hd hbud hSf hSr hSm hfree hcpy hcpyM hκ h3).mono fun _ hx ↦ hx.imp_right
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.release h (by omega), h3⟩

/-- **1856 to 2656 with the cuts at 2009 and 2624 kept**, or to a stop in `Stp`. -/
theorem nested_run {Stp : MachineState → Prop} [StopOk Stp a] (hp : Placed code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hSf : Sd + drainFrame + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ)
    (hτ : TausFit a.layout) (hfills : FillsRun Stp rt S cd T pool wp cell tb sc)
    (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s)
    (W : StateWindow rt S σ0 σw T pool wp cell tb sc a m0 s.data) :
    Eventually (step1 Host.exe) (fun joined ↦ Stp joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
      KsAt joined.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
      Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
        Exec2624 rt S a (stackQ s.data) mid.data ∧
        Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
          BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 stop.data ∧
          StackAt (stackQ s.data) stop.data) mid)) joined)) s :=
  (site_2009 (Stp := Stp) hp hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo hA).mono fun st hx ↦ by
    have h9 : At2009 none Stp (stackQ s.data) rt S σ0 T pool wp cell sc a cd tb m0 st :=
      hx.imp id fun hx ↦ ⟨g, s, cut_stack hA, hx⟩
    rcases lanes_2009 h hL (by omega) (by rw [hκ]; exact Nat.two_pow_pos κ) W h9 with h1 | ⟨h1, h2⟩
    · exact .inl h1
    exact .inr ⟨h1, h2, run_2009 hp hpC hpM h hL hd (by omega) hSf hSr hSm hfree hcpy hcpyM hκ hτ hfills h9⟩

end

#guard_axioms cut_stack
#guard_axioms lanes_2009
#guard_axioms run_2009
#guard_axioms nested_run

end ProverAsm.Layout.X64.Build
