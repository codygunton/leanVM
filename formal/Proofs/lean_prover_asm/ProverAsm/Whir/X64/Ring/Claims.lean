module

public import ProverAsm.Whir.X64.Ring.Start
public import ProverAsm.Whir.X64.Ring.Walks
public meta import ProverAsm.Whir.X64.Ring.Walks

/-!
# The ring switch's claims phase, step by step

The fragment runs from `m0` (`RingPre`, `Ring.Start`) with the outer memory `OutR`: what code that dispatches
may write from `m0` but the start's regions (`ringRegions`). At `c0` the state is the start (`P0`); the walk
`w0` reaches `malloc`'s call for the states' buffer, and `malloc` returns at `cM` with `PM` (`c0_call`): the
runtime along the fragment, and the block in RAX (ghost 26) null or handed out along the fragment.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Commit.X64.Keep (inRange_add)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the start's regions. -/
abbrev OutR (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData) :
    BitVec 64 → Prop :=
  OutF S σ0 pool wp T sc m0 (ringRegions m0)

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The facts at `cM`: the direction flag clear; the runtime along the fragment at some `σ`; the states' buffer
(ghost 26) null, or `1560` bytes handed out along the fragment and aligned as `malloc`'s. -/
def PM (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ, RtF rt σ0 T sc m0 σ d ∧
    (g 26 = 0 ∨ (g 26 ≠ 0 ∧ FreshF σ0 σ m0 (g 26, 1560) d ∧ MallocAligned 1560 (g 26)))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **`malloc`'s call from the start to `cM`**: from `c0`, through `w0` and `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack), the run reaches `cM` with `PM`. -/
theorem c0_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutR S σ0 pool wp T sc m0) (fun _ _ => False) cM
      (PM rt σ0 T sc m0) g' st2) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hoff := ring_off h hS8 hA
  obtain ⟨hRt, -, hdf, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS⟩ := w0_malloc_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hb0 : (c0.envAt k (startG m0) m0).base 0 = fragBase m0 := base17 hA
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 : RtF rt σ0 T sc m0 σ0 st1.data := RtF.walk hF hstk hS8 hA rfl (rtF_start hRt) hm (by decide) hwr
  have hPc : RtPre rt Sr σ0 st1.data :=
    callee_rtPre hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 fun _ h => .inl h
  have hrdi : (reg st1.data .rdi).toNat = 1560 := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdiS]
    rfl
  have hreg : ∀ (r : Nat) (a : BitVec 64) (n : Nat), (c0.envAt k (startG m0) m0).regions[r]? = some (a, n) →
      ∀ i < n, InRegions (ringRegions m0) (a + BitVec.ofNat 64 i) := fun r a n hr i hi =>
    ⟨(a, n), List.mem_of_getElem? (by rw [c0_env_regions] at hr; exact hr),
      inRange_add a hi (by have := hA.wf.noWrap r a n hr; omega)⟩
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, hm.df.trans hdf⟩ rfl (σ := [])
    (res := [(.rax, 26)]) (resM := []) (p := 5) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  refine ⟨call_eff hoff hstk hSr hA hreg hm hrsp (fun _ h => .inl h) (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
    fun q hq => by simp [cM] at hq,
    fun a ha => .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _) hcov
      (ha.resolve_right fun h => h)), hdf2, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_,
      fun b' hb' _ => ?_⟩, ?_⟩
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact .inl h
    · exact .inr (unm_of_kept hk1 h)
    · exact h.elim
  · rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩
    · exact hl ▸ hb'
    · exact hl ▸ List.mem_cons_of_mem _ hb'
  · show reg st2.data .rax = 0 ∨ (reg st2.data .rax ≠ 0 ∧ FreshF σ0 σ1 m0 (reg st2.data .rax, 1560) st2.data ∧
      MallocAligned 1560 (reg st2.data .rax))
    rcases hal.2 with ⟨h0, -⟩ | ⟨h0, hH, hal', hl⟩
    · exact .inl h0
    · rw [hrdi] at hH hal' hl
      exact .inr ⟨h0, freshF_of_handed hRt.2.2.1 hk1 (fun _ h => .inl h) hH (hl ▸ List.mem_cons_self) (show 0 < 1560 by decide),
        hal'⟩

end

end

end ProverAsm.Whir.X64.Ring
