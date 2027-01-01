module

public import ProverAsm.Layout.X64.Build.D2.Site
public import ProverAsm.Layout.X64.Build.Disp.Cold

/-!
# The pad tail's dispatch (D2) with no pool: 1038 to 1069 (x86-64)

`d2_cold`: from S2's end with no pool: the rest zeroed on the build's own thread, to D2's end with still no pool; or
the setup of the
pool (1470), to a stop inside it or to 1069, where the dispatch goes on (`Cold2`).

`TailOn` is `Tail` with the runtime `σ` of its facts named, so that the setup starts from the same `σ`.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Runtime.X64.DispSite (ColdEnd PoolUpAt SetupNamed SetupRun)
open ProverX64V3Clmul.DispKit (NamedCall)
open ProverAsm.Model.Witness.Columns (Win Bufs splitStack committedLen carve placedOrder)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **`Tail` at the runtime `σ`.** -/
structure TailOn [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (σ : RtState) (J : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : BaseK (threadsOf cold T) k a tb it m0 g d
  rest : ∃ wins placed, carve (g 94).toNat (placedOrder a.stackLayout.placements)
      (Array.replicate a.stackLayout.placements.length Win.empty) 0 =
      some (wins, placed) ∧ g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ (g 183).toNat = (g 94).toNat - placed ∧
    ∃ σc dc ba, BufMem σ0 m0 a g ba (bufs0 (g 94).toNat (stepsOf a)) wins σc dc ∧
      (∀ x ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)), 0 < x.2 → x ∈ σ.live) ∧
      (∀ x ∈ keptB g, ∀ q, InRange x.1 x.2 q → d.dmem.get? q = dc.dmem.get? q)
  past : PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d
  zero : ∀ i < J, WordAt d.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0

/-- **1069 with a new pool**: the cut at the test (1066) in the state `d` of the run, the first pool made from there
(`ColdEnd`), and
the runtime `σ` before the setup is the one of the cut's facts. -/
def Cold2 [Host] (rt : Runtime) (Si S : Nat) (σ0 : RtState) (n : Nat) (pool wp cell : BitVec 64) (tb : BitVec 64)
    (off : Nat)
    (line : BitVec 64 × Nat) (a : BuildArgs) (k : Nat) (m0 : MachineData) (e : MachineState) : Prop :=
  e.pc = Host.addrOf (k + 1069) ∧ 2 ≤ n ∧ ∃ g d σ m σ' p wp', 0 < (g 183).toNat ∧
    AtT k m0 c1066 (TailOn (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a k tb
        (tb + addrOf inTaskDtpoffLabel) m0 σ 0) g d ∧
    ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) d.data m e.data σ' p wp'

/-- **`Cold2` with the pool of the setup's call `r`**, entered with the data `m`. -/
def Cold2By [Host] (rt : Runtime) (Si S : Nat) (σ0 : RtState) (n : Nat) (pool wp cell : BitVec 64) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (a : BuildArgs) (k : Nat) (m0 m : MachineData) (r : SetupRun) (e : MachineState) : Prop :=
  e.pc = Host.addrOf (k + 1069) ∧ 2 ≤ n ∧ ∃ g d, 0 < (g 183).toNat ∧
    AtT k m0 c1066 (TailOn (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a k tb (tb + addrOf inTaskDtpoffLabel) m0 r.σ 0) g d ∧
    ColdEnd rt Si r.σ tb off line n (rspOf m0) (PlAt tb off) d.data m e.data r.σ' r.p r.wp

end

public section

section
variable [Host] {cold : Option Nat} {rt : Runtime} {S Sr Si off n : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb it
    : BitVec 64}
  {sc : Scratches} {line : BitVec 64 × Nat} {a : BuildArgs} {k J : Nat} {m0 d : MachineData} {g : Nat → BitVec 64} {st
      : MachineState}

theorem TailOn.tail (H : TailOn cold rt S σ0 T pool wp cell sc a k tb it m0 σ J g d) :
    Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d :=
  let ⟨wins, placed, h1, h2, h3, σc, dc, ba, hb, hl, hs⟩ := H.rest
  ⟨H.base, ⟨wins, placed, h1, h2, h3, σc, dc, ba, σ, hb, H.past, hl, hs⟩, H.zero⟩

theorem Tail.on (H : Tail cold rt S σ0 T pool wp cell sc a k tb it m0 J g d) :
    ∃ σ, TailOn cold rt S σ0 T pool wp cell sc a k tb it m0 σ J g d :=
  let ⟨wins, placed, h1, h2, h3, σc, dc, ba, σ, hb, P, hl, hs⟩ := H.rest
  ⟨σ, H.base, ⟨wins, placed, h1, h2, h3, σc, dc, ba, hb, hl, hs⟩, P, H.zero⟩

theorem Cold2By.cold2 {m : MachineData} {r : SetupRun} {e : MachineState} (h : Cold2By rt Si S σ0 n pool wp cell tb off line a k m0 m r e) : Cold2 rt Si S σ0 n pool wp cell tb off line a k m0 e :=
  let ⟨h1, h2, g, d, h3, h4, h5⟩ := h; ⟨h1, h2, g, d, _, m, _, _, _, h3, h4, h5⟩

/-- **D2 with no pool, with the setup's call and return named**: from S2's end (1038) to D2's end (1552) and no call of the setup is named, or past the test of `POOL` (1069) with the pool of the call `r` (`Cold2By`). -/
theorem d2_cold_call {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs)
    (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0)
    (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr)
    (hA : AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 c1038 (PEAt
        (some n) rt S σ0 1 pool wp cell
      (coldScratch tb off line) a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    SetupNamed rt Si tb off n (PlAt tb off) Gs (fun o e ↦ o = none ∧ EndAt (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a k tb m0 e ∨
      ∃ c b r, o = some (c, b, r) ∧ Cold2By rt Si S σ0 n pool wp cell tb off line a k m0 c.data r e) st := by
  refine NamedCall.pre (start_step hp h hSr hms hA) fun s hs ↦ ?_
  rcases hs with ⟨hn, g1, h0, hB⟩ | hs
  · obtain ⟨σ, H⟩ := hB.p.on
    refine (cold_pool_call hp coldOk2 hup hl hi hc h hn hlt h8 hSi H.past hB.pc (rsp_cut hB rfl rfl) H.base.base.1).map (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ h ↦ h)
      fun c b r hb ↦ ⟨r, hb, fun e ⟨_, _, σ', p, wp', ho, hpc, _, E⟩ ↦ ?_⟩
    cases ho
    exact .inr ⟨c, b, _, rfl, hpc, hn, g1, s, h0, hB.imp H, E⟩
  · exact .none (.done _ (.inl ⟨rfl, hs⟩))

/-- **D2 with no pool**: from S2's end (1038) to D2's end (1552) with no pool; or to a stop inside the setup, or past
the test of `POOL`
(1069) with a pool. -/
theorem d2_cold {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs)
    (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0)
    (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr)
    (hA : AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 c1038 (PEAt
        (some n) rt S σ0 1 pool wp cell
      (coldScratch tb off line) a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e ↦ EndAt (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a k tb m0 e ∨
      Gs e ∨ Cold2 rt Si S σ0 n pool wp cell tb off line a k m0 e) st :=
  (d2_cold_call hp hup hl hi hc h hlt h8 hSi hSr hms hA).eventually (fun _ h ↦ h.elim (fun h ↦ .inl h.2) fun ⟨_, _, _, h, _⟩ ↦ nomatch h) (fun _ h ↦ .inr (.inl h))
    fun _ _ _ _ _ h ↦ h.elim (fun h ↦ nomatch h.1) fun ⟨_, _, _, _, h⟩ ↦ .inr (.inr h.cold2)

end

end

#guard_axioms d2_cold_call
#guard_axioms d2_cold
#guard_axioms Cold2By.cold2

end ProverAsm.Layout.X64.Build.D2
