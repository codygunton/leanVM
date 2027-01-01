module

public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.Reach
public import ProverAsm.Runtime.X64.BuildStage
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.FinishGrow

/-!
# `finish_grow`'s error with its cause (x86-64)

`finish_grow` answers the error `1` at `out` when its size overflows or passes `2^63 - align` (an invalid layout), or
when the allocator failed. `fg_named`: on a valid layout the error has its cause, a call of `finish_grow`'s stage
(`fgStage`: its `malloc` or `realloc`) that answered `0` on the run from the entry (`FgNamed`). `fgQ_named` is
`FgSpecQ` with that cause, the contract that `do_reserve_and_handle`'s named stops take.

The steps are `FinishGrow`'s, with the run kept (`At2.walkReach`, `eventually_reaches`): `postR_stepT` and
`postM_stepT` give the tag `0` or the allocator's answer `0`; `entry_stepN` and `mal_stepN` keep the call.
-/

namespace ProverAsm.Runtime.X64.FinishGrow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.FinishGrowCore

set_option Elab.async false

@[expose] public section

/-- **`finish_grow`'s error has its cause**, for the call entered with `m` at the copy placed at `k`, ending at `st`:
when `out` holds the error `1` and the layout was valid, a call of `finish_grow`'s stage answered `0` on the run from
the entry to `st`. -/
def FgNamed [Host] (k size : Nat) (m : MachineData) (st : MachineState) : Prop :=
  word st.data.dmem (reg m .rdi) = 1#64 → nbOf size m + (reg m .r8).toNat ≤ 2 ^ 63 →
    ∀ exit, (fgStage k exit).FailedIn ⟨m, Host.addrOf k⟩ st

end

public section

variable [Host] {ρ : Label → Label} {k : Nat} {rt : Runtime} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call at `c1` reached from `s0`** (of `l`, returning to `e`) that answered `0` at its return `c2`, the run then
on to `st`. -/
theorem answered_of {s0 c1 c2 st : MachineState} {l : Label} {e : Int64} (h01 : Reaches s0 c1)
    (hpc : c1.pc = Kraken.label! l ∧ retOf c1.data = e) (h12 : Reaches c1 c2) (h2 : c2.pc = e)
    (hrsp : rspOf c2.data = rspOf c1.data + 8#64) (h0 : reg c2.data .rax = 0) (h2s : Reaches c2 st) :
    AnsweredVia s0 l e (· = 0) (fun _ _ ↦ True) st :=
  ⟨c1, c2, ⟨h01, hpc.1, hpc.2⟩, h12, h2, hrsp, h0, trivial, h2s⟩

/-- A cause on the run from `c` is one on the run from a state that reaches `c`. -/
theorem _root_.ProverAsm.Runtime.AnsweredVia.pre {s0 c st : MachineState} {l : Label} {e : Int64}
    {C : BitVec 64 → Prop} {why : MachineState → MachineState → Prop} (h0 : Reaches s0 c)
    (h : AnsweredVia c l e C why st) : AnsweredVia s0 l e C why st :=
  let ⟨c', r, h1, h2⟩ := h
  ⟨c', r, ⟨h0.trans h1.1, h1.2⟩, h2⟩

/-- **RSP at a call's return is 8 above the call's**: at the call the frame's base (`ptr 0 0`), after it `ptr 0 8`. -/
theorem rsp_ret {F : Nat} {env1 env2 : Env} {d1 d2 : MachineData}
    (h1 : env1.regions = frameRs F m0) (h2 : env2.regions = frameRs F m0)
    (e1 : rspOf d1 = (Sym.ptr 0 0).eval env1) (e2 : rspOf d2 = (Sym.ptr 0 8).eval env2) :
    rspOf d2 = rspOf d1 + 8#64 := by
  rw [e1, e2]
  show env2.base 0 + BitVec.ofInt 64 8 = env1.base 0 + BitVec.ofInt 64 0 + 8#64
  rw [Env.base_eq (env := env1) (b := rspOf m0 - BitVec.ofNat 64 F) (n := F + 8) (by rw [h1]; rfl),
    Env.base_eq (env := env2) (b := rspOf m0 - BitVec.ofNat 64 F) (n := F + 8) (by rw [h2]; rfl)]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

/-- **After `realloc`**: `postR_step`, with the tag `0` at `out` or RAX (ghost 20) `0`. -/
theorem postR_stepT (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (hS : 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S size σ0 m0 st' ∧
      (g 20 = 0 ∨ word st'.data.dmem (reg m0 .rdi) = 0#64)) st := by
  have hb1 : (postR.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [show (postR.envAt k g st.data).regions = frameRs 80 m0 from mid_regions hA]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostR rfl) ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel), .inr ?_⟩,
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel), .inl ?_⟩, trivial⟩
  · have h0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at h0
    exact h0
  · have hz := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    exact of_decide_eq_true (cZero_spec hz).symm

/-- **After `malloc`**: `postM_step`, with the tag `0` at `out` or RAX (ghost 20) `0`. -/
theorem postM_stepT (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (hS : 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S size σ0 m0 st' ∧
      (g 20 = 0 ∨ word st'.data.dmem (reg m0 .rdi) = 0#64)) st := by
  have hb1 : (postM.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [show (postM.envAt k g st.data).regions = frameRs 80 m0 from mid_regions hA]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostM rfl) ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel), .inr ?_⟩,
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel), .inl ?_⟩, trivial⟩
  · have h0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at h0
    exact h0
  · have hz := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    exact of_decide_eq_true (cZero_spec hz).symm

/-- **The call of `malloc`, named**: from `mal`, reached from the entry, the function returns (`Done`), and its
error on a valid layout is `malloc`'s answer `0` (`FgNamed`). -/
theorem mal_stepN (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (hmal : MallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g st)
    (hr0 : Reaches ⟨m0, Host.addrOf k⟩ st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S size σ0 m0 st' ∧ FgNamed k size m0 st') st := by
  refine At2.walkReach hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wMal rfl) ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ hr1 ↦ ?_, trivial⟩
  have E := mal_call (hmal σ0) (fun _ h _ ↦ h) hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine (eventually_reaches E).bind fun st2 ⟨⟨g', hA2⟩, hr2⟩ ↦ ?_
  refine (eventually_reaches (postM_stepT hp (by omega) hpre hA2)).mono
    fun st3 ⟨⟨hD, h20⟩, hr3⟩ ↦ ⟨hD, fun hw _ _ ↦ ?_⟩
  have h0 : g' 20 = 0 := h20.resolve_right fun h ↦ absurd (hw.symm.trans h) (by decide)
  exact ⟨_, List.mem_cons_self, answered_of (hr0.trans hr1) hpc hr2 hA2.pc
    (rsp_ret (mid_regions hA) (mid_regions hA2) (hm.regs .rsp (.ptr 0 0) rfl) (hA2.m.regs .rsp (.ptr 0 8) rfl))
    ((hA2.m.regs .rax (.var 20) rfl).trans h0) hr3⟩

/-- **The entry's walk, named**: the error of an invalid layout returns; capacity `0` goes to `mal`, reached from
the entry; else the call of `realloc`, whose error on a valid layout is its answer `0` (`FgNamed`). -/
theorem entry_stepN (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st' ↦ (Done rt S size σ0 m0 st' ∧ FgNamed k size m0 st') ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g' st' ∧
        Reaches ⟨m0, Host.addrOf k⟩ st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS80 72
  refine At2.walkReach hp hA (cuts := [82]) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wEntry rfl)
    ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩ _
    exact (no_dangling hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩ hr
    exact .done _ (.inr ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS80 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel), hr⟩)
  · intro _ ⟨_, hc, _⟩ _
    exact (no_posix hpre.args hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩ hr1
    have E := entry_realloc (regs := midRegs) (words := frameWords) (hre σ0 _) (fun _ h _ _ _ ↦ h) hS hpre hA hm
      hpc hc.2.1 hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine (eventually_reaches E).bind fun st2 ⟨⟨g', hA2⟩, hr2⟩ ↦ ?_
    refine (eventually_reaches (postR_stepT hp hS80 hpre hA2)).mono
      fun st3 ⟨⟨hD, h20⟩, hr3⟩ ↦ .inl ⟨hD, fun hw _ _ ↦ ?_⟩
    have h0 : g' 20 = 0 := h20.resolve_right fun h ↦ absurd (hw.symm.trans h) (by decide)
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, answered_of hr1 hpc hr2 hA2.pc
      (rsp_ret (entry_regions 80 72 m0) (mid_regions hA2) (hm.regs .rsp (.ptr 0 0) rfl)
        (hA2.m.regs .rsp (.ptr 0 8) rfl))
      ((hA2.m.regs .rax (.var 20) rfl).trans h0) hr3⟩
  · intro _ ⟨_, hc, _⟩ _
    exact (no_posix hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩ _
    refine .done _ (.inl ⟨entry_err hpre hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel), fun _ hle ↦ ?_⟩)
    -- an error of the entry is an invalid layout
    exfalso
    obtain ⟨-, hg92, -⟩ := ghosts hpre.args hA.fixed
    have hok := cOk_of_le (env := (fgEntry 80 72).envAt k (g0 80 m0) m0) (by
      show (g0 80 m0 9).toNat * (g0 80 m0 2).toNat + (g0 80 m0 8).toNat ≤ 2 ^ 63
      rw [hg92, show g0 80 m0 8 = reg m0 .r8 from hA.fixed.regs .r8]
      exact hle)
    exact absurd (hok.symm.trans hc.1) (by decide)

/-- **`finish_grow` of `lean_vm_core`, its error named**: it returns (`Done`), and its error on a valid layout is a
failed call of its stage (`FgNamed`). -/
theorem fg_named (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st ↦ Done rt S size σ0 m0 st ∧ FgNamed k size m0 st) ⟨m0, Host.addrOf k⟩ := by
  have hp' : NativeRustcX64.Placed (code.map (relabel id)) k := by rwa [map_relabel_id]
  refine (entry_stepN hp' hre hS hpre).bind fun st h ↦ ?_
  rcases h with h | ⟨g, hA, hr⟩
  · exact .done _ h
  · exact mal_stepN hp' hmal hS hpre hA hr

/-- **`FgSpecQ` with the error named**: `finish_grow`'s contract as `do_reserve_and_handle` calls it, for an
alignment dividing `8`, and its error on a valid layout a failed call of its stage. -/
theorem fgQ_named (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) {al : Nat} (hal : al ∣ 8) (σ : RtState) :
    Spec (Kraken.label! fgSym) (FgPreQ al rt S size σ)
      (fun m m' ↦ FgPostQ al rt S size σ m m' ∧ FgNamed k size m ⟨m', retOf m⟩) := by
  intro m hpre
  have h8 : 8 ≤ nbOf size m := hpre.2.2.2.2.1.1
  have hr8 : (reg m .r8).toNat = al := hpre.2.2.1.2
  rw [show Kraken.label! fgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine (fg_named hp hmal hre hS (hpre.fgPre (Nat.le_of_dvd (by decide) hal)).al).mono
    fun ⟨d, p⟩ ⟨⟨hpc, hrsp, hq⟩, hn⟩ ↦ ?_
  dsimp only at hpc
  subst hpc
  refine ⟨rfl, hrsp, ⟨by rwa [hr8] at hq, fun hw ↦ ?_⟩, hn⟩
  obtain ⟨-, σ', -, -, ⟨hw1, -⟩ | ⟨-, -, -, hma, -⟩⟩ := hq
  · exact absurd (hw.symm.trans hw1) (by decide)
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero (hma 3 (by decide) h8)))

end

end ProverAsm.Runtime.X64.FinishGrow

#guard_axioms ProverAsm.Runtime.X64.FinishGrow.fg_named
#guard_axioms ProverAsm.Runtime.X64.FinishGrow.fgQ_named
