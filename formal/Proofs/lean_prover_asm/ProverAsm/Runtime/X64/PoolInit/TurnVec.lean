module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Runtime.X64.PoolInit.TurnWalk
public import ProverAsm.Runtime.X64.PoolInit.Walks
public import ProverAsm.Runtime.X64.PoolInit.Many
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.Many

/-!
# The zero-byte test of `"RUST_MIN_STACK"` (x86-64)

Directives `164` to `175` of the pool's setup look for a zero byte in the variable's name, in vector registers. The
symbolic executor does not have all these instructions, and the answer is not needed: both branches after the test are
proved. `zero_test`: the twelve directives, one machine step each, change no byte of memory and only RAX, RCX, the flags
and the vector registers (`Quiet`). The mask `.LCPI593_0` has to be mapped; its bytes play no role.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open Kraken.X64 (Operation)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- From `d` to `d'` no byte of memory changed, nor a register but RAX and RCX, nor the direction flag. -/
structure Quiet (d d' : MachineData) : Prop where
  mem : ∀ q, d'.dmem.get? q = d.dmem.get? q
  df : d'.df = d.df
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → d'.regs.get64 r = d.regs.get64 r

/-- The mask of the zero-byte test. -/
def nulMask : Label := ".LCPI593_0"

sym_walk wV1 := run code jumpTargets [166] 165 frameS
sym_walk wV2 := run code jumpTargets [169] 167 frameS

/-- What a quiet walk leaves in a register: all but RAX and RCX as they were. -/
def quietVal : Reg64 → Option Sym
  | .rax | .rcx => none
  | .rsp => some (.ptr 0 8)
  | r => some (.reg r)

/-- A walk's last state without writes, the registers as `quietVal` says. -/
def QuietS (S : SState) : Prop := S.mem = [] ∧ ∀ r v, quietVal r = some v → S.reg r = some v

end

public section

theorem wV1_quiet : QuietS wV1.S0 :=
  ⟨by decide +kernel, fun r v h ↦ by cases r <;> cases h <;> decide +kernel⟩
theorem wV2_quiet : QuietS wV2.S0 :=
  ⟨by decide +kernel, fun r v h ↦ by cases r <;> cases h <;> decide +kernel⟩

theorem Quiet.trans {d d' d'' : MachineData} (h : Quiet d d') (h' : Quiet d' d'') : Quiet d d'' :=
  ⟨fun q ↦ (h'.mem q).trans (h.mem q), h'.df.trans h.df,
    fun r h1 h2 ↦ (h'.regs r h1 h2).trans (h.regs r h1 h2)⟩

variable [Host] {k : Nat}

/-- One directive of the closure, run by its semantics. -/
theorem dir_run (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k) {i : Nat} {d : Directive}
    (hi : ProverX64V3Clmul.Pool.ParallelPoolClosure02.code[i]? = some d) {s : MachineData}
    {post : MachineState → Prop}
    (h : (Directive.interp d s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (k + i + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All post) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf (k + i)⟩ :=
  Host.eventually_of_interp (placed_infix hp hi) h

/-- What a step of the test leaves, at directive `j`. -/
@[expose] def At (k j : Nat) (s : MachineData) (st : MachineState) : Prop := st.pc = Host.addrOf (k + j) ∧ Quiet s st.data

/-- A state with other vector registers. -/
theorem at_zmms {s : MachineData} {j : Nat} (z : RegZmms) : At k j s ⟨{ s with zmms := z }, Host.addrOf (k + j)⟩ :=
  ⟨rfl, fun _ ↦ rfl, rfl, fun _ _ _ ↦ rfl⟩

omit [Host] in
/-- **A load of mapped bytes runs on.** -/
theorem loadAvx_all {s : MachineData} {a : BitVec 64} {w : AvxWidth} {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (hm : Mapped s.dmem a w.bytes) (h : ∀ v, (ret v s).All post) :
    (s.loadAvx a w ret).All post := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (loadInt_isSome_of_get? s.dmem a w.bytes hm)
  unfold MachineData.loadAvx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All_require_read_access, hx]
  exact h _

omit [Host] in
theorem ptr8_eval [Kraken.Labels] (env : Env) : (Sym.ptr 0 8).eval env = env.base 0 + 8#64 := by
  show env.base 0 + BitVec.ofInt 64 8 = _
  rfl

/-- **A walk without writes is quiet.** -/
theorem quiet_match {env : Env} {S : SState} {d d' : MachineData} (hm : Match env S d') (hwf : env.WFRo)
    (hq : QuietS S) (he : env.mem0 = d.dmem) (hr : ∀ r, env.regs r = d.regs.get64 r)
    (hb : env.base 0 + 8#64 = d.regs.get64 .rsp) (hdf : d'.df = d.df) : Quiet d d' := by
  refine ⟨fun q ↦ ?_, hdf, fun r h1 h2 ↦ ?_⟩
  · rw [← he]
    by_cases hin : ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
        b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + sz
    · obtain ⟨r, b, sz, hb, h1, h2⟩ := hin
      have hab := Env.addr_in_ro hwf hb h1
      rw [hab, hm.mem r b sz hb _ (by omega), hq.1]
      rfl
    · exact hm.outside q fun r b sz hb hc ↦ hin ⟨r, b, sz, hb, hc⟩
  · have same : ∀ r, quietVal r = some (.reg r) → d'.regs.get64 r = d.regs.get64 r := fun r h ↦
      (hm.regs _ _ (hq.2 r _ h)).trans (hr r)
    cases r
    case rax => exact absurd rfl h1
    case rcx => exact absurd rfl h2
    case rsp => exact (hm.regs _ _ (hq.2 .rsp _ rfl)).trans ((ptr8_eval env).trans hb)
    all_goals exact same _ rfl

section Test

variable {A : BitVec 64} {s : MachineData}

/-- A quiet walk over the frame, from directive `i` to `j`. -/
theorem quiet_walk (hp : NativeRustcX64.Placed code k) {i j : Nat} {cs : List (SBool × Bool)} {S : SState}
    (hw : run code jumpTargets [j] i frameS = some [⟨cs, S, .at j⟩]) (hq : QuietS S)
    (hr : s.regs.get64 .rsp = A + 8#64) (hm : Mapped s.dmem A 744) (hn : NoWrap A 744) :
    Eventually (step1 Host.exe) (At k j s) ⟨s, Host.addrOf (k + i)⟩ := by
  let env : Env := Env.ofMachine s [(A, 744)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hm, hn⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have h0 : Match env frameS s := match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (ptr8_eval env).symm, trivial⟩ trivial trivial trivial
  refine (walk_df hp hw hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; trivial) rfl h0).mono fun st ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  exact ⟨hh.2.2, quiet_match hh.1 hwf hq rfl (fun _ ↦ rfl) hr.symm hdf⟩

/-- **The zero-byte test**: directives `164` to `175`. -/
theorem zero_test (hp : NativeRustcX64.Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 164))
    (hr : rspOf st.data = A + 8#64) (hm : Mapped st.data.dmem A 744) (hn : NoWrap A 744)
    (hmask : Mapped st.data.dmem (addrOf nulMask) 16) : Eventually (step1 Host.exe) (At k 176 st.data) st := by
  -- one step more
  have next : ∀ {i j : Nat} {st0 : MachineState}, Eventually (step1 Host.exe) (At k i st.data) st0 →
      (∀ s, Quiet st.data s → Eventually (step1 Host.exe) (At k j s) ⟨s, Host.addrOf (k + i)⟩) →
      Eventually (step1 Host.exe) (At k j st.data) st0 := fun h hs ↦ h.bind fun st' ⟨hpc', hq⟩ ↦ by
    obtain ⟨d, pc⟩ := st'
    obtain rfl : pc = _ := hpc'
    exact (hs d hq).mono fun _ h' ↦ ⟨h'.1, hq.trans h'.2⟩
  have hrs : ∀ s, Quiet st.data s → s.regs.get64 .rsp = A + 8#64 := fun s hq ↦ (hq.regs .rsp nofun nofun).trans hr
  have hms : ∀ s, Quiet st.data s → Mapped s.dmem A 744 := fun s hq i hi ↦ by rw [hq.mem]; exact hm i hi
  have h164 : Eventually (step1 Host.exe) (At k 165 st.data) st := by
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = _ := hpc
    exact dir_run hp (i := 164) rfl (at_zmms _)
  have h165 := next h164 fun s hq ↦ quiet_walk hp wV1 wV1_quiet (hrs s hq) (hms s hq) hn
  have h166 := next (j := 167) h165 fun s _ ↦ dir_run hp (i := 166) rfl (at_zmms _)
  have h167 := next h166 fun s hq ↦ quiet_walk hp wV2 wV2_quiet (hrs s hq) (hms s hq) hn
  have h169 := next (j := 170) h167 fun s _ ↦ dir_run hp (i := 169) rfl (at_zmms _)
  have h170 := next (j := 171) h169 fun s hq ↦ dir_run hp (i := 170) rfl (by
    have ha := ofInt_rip (Host.addrOf (k + 170 + 1)) (Kraken.label! nulMask)
    have hm' : Mapped s.dmem ((BitVec.ofInt 64 ((Host.addrOf (k + 170 + 1)).toInt + 0 +
        (Kraken.label! nulMask - Host.addrOf (k + 170 + 1)).toInt)).zeroExtend 64) AvxWidth.W128.bytes := by
      rw [ha]
      intro i hi
      rw [hq.mem]
      exact hmask i hi
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp]
    exact loadAvx_all hm' fun _ ↦ at_zmms _)
  have h171 := next (j := 172) h170 fun s _ ↦ dir_run hp (i := 171) rfl (at_zmms _)
  have h172 := next (j := 173) h171 fun s _ ↦ dir_run hp (i := 172) rfl (at_zmms _)
  have h173 := next (j := 174) h172 fun s _ ↦ dir_run hp (i := 173) rfl (at_zmms _)
  have h174 := next (j := 175) h173 fun s _ ↦ dir_run hp (i := 174) rfl (at_zmms _)
  exact next h174 fun s _ ↦ dir_run hp (i := 175) rfl
    (And.intro rfl ⟨fun _ ↦ rfl, rfl, fun _ _ h2 ↦ get64_set64_ne _ _ (Ne.symm h2)⟩)

end Test

/-- **The turn after a quiet stretch.** -/
theorem TurnAt.quiet {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
    {m d d' : MachineData} {tbs : Nat → BitVec 64} {Bs R : List Topo.Blk}
    (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hq : Quiet d d') :
    TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d' :=
  hi.step (W := fun _ ↦ False) h hs (fun q h0 ↦ by rw [hq.mem]; exact h0) (fun q _ ↦ hq.mem q) (fun _ h ↦ h.elim)
    (fun q _ h0 ↦ by rw [hq.mem]; exact h0) (hq.df.trans hi.df)

end

#guard_axioms zero_test

end ProverAsm.Runtime.X64.PoolInit
