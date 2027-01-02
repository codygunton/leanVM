module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
public import ProverX64V3Clmul.Runtime.Threads.Start.LazyInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit

/-!
# `LazyKey::lazy_init`'s install of `DTORS`, one step from any memory (threads, a thread's start)

`lazy_init` installs its key by `lock cmpxchgq %rdi, DTORS(%rip)` (directive 30): where `DTORS` still holds RAX (`0`,
no key yet) it takes RDI and ZF is set; else RAX takes the word, memory is as it was and ZF is clear. Every starting
thread may run it, so the step is taken from whatever memory it finds. As `Pool/Join.lean`'s `join201`: the symbolic
executor does not step it, `stepCmpxchg` gives both states and the condition, `ok_lockCmpxchgFork` the machine step to
one of them.

- `cas30`: from any memory in which `DTORS` is data, either it was RAX, now is RDI, ZF set, nothing else changed; or
  it was not RAX, memory unchanged, RAX the word, ZF clear.
-/

namespace ProverAsm.Threads.Start.LazyInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Threads.DrainWalk
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

@[expose] public section

/-- `DTORS`'s address, RIP-relative. -/
def casAddr : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label dtorsLabel) .after_current_instruction }

/-- `lock cmpxchgq %rdi, DTORS(%rip)`, the install (directive 30). -/
def casD : Directive := .instr (.regular .W64 .W64 (.lock (.cmpxchg (.low .rdi .W64)) casAddr))

/-- At the install: `DTORS`'s word alone, at its label. -/
def tCas : SState := init [8] [] [(dtorsLabel, 0)]

/-- The states after the install, if it succeeds and if not, and the condition. -/
def casR : SState × SState × SBool := (stepCmpxchg casD tCas).getD (init [], init [], .lit false)

/-- `DTORS`'s address. -/
abbrev dtorsAt [Kraken.Labels] : BitVec 64 := (Kraken.label! dtorsLabel).toBitVec

theorem casD_at : LazyKeyLazyInit.code[30]? = some casD := by decide +kernel

theorem casR_eq : stepCmpxchg casD tCas = some (casR.1, casR.2.1, casR.2.2) := by decide +kernel

theorem casR_ok : (casR.1.mem = [⟨0, 0, 8, .reg .rdi⟩] ∧ casR.1.flags.zf = some (.lit true)) ∧
    (casR.2.1.reg .rax = some (.load 0 0 8) ∧ casR.2.1.mem = [] ∧ casR.2.1.flags.zf = some (.lit false)) ∧
    casR.2.2 = .cmp .eq .W64 (.reg .rax) (.load 0 0 8) := by decide +kernel

theorem casR_regs (r : Reg64) : casR.1.reg r = tCas.reg r ∧ (r ≠ .rax → casR.2.1.reg r = tCas.reg r) := by
  cases r <;> exact ⟨by decide +kernel, fun h ↦ by first | exact absurd rfl h | decide +kernel⟩

end

public section

variable [Host] {k : Nat} {m : MachineData}

/-- `DTORS`'s environment is well formed and describes `m` from `tCas`. -/
theorem envD_ok (hnw : NoWrap dtorsAt 8) (hmap : Mapped m.dmem dtorsAt 8) :
    (envC m dtorsAt).WF ∧ Match (envC m dtorsAt) tCas m := by
  refine ⟨Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial⟩
  exact hnw

/-- **`lazy_init`'s install of its key** (`lock cmpxchgq %rdi, DTORS(%rip)`, directive 30), from any memory in which
`DTORS` is data: where it held RAX it now holds RDI, ZF is set and nothing else changed; where not, memory is as it
was, RAX holds the word, ZF is clear and the other registers are as they were. The direction flag is kept either
way. It reads and writes `DTORS`' 8 bytes alone. -/
theorem cas30 (hp : Placed LazyKeyLazyInit.code k) (hnw : NoWrap dtorsAt 8) (hmap : Mapped m.dmem dtorsAt 8) :
    step1Acc (InRange dtorsAt 8) (InRange dtorsAt 8) Host.exe ⟨m, Host.addrOf (k + 30)⟩ fun st ↦
      st.pc = Host.addrOf (k + 30 + 1) ∧ st.data.df = m.df ∧
      ((wordOf m.dmem dtorsAt 8 = (reg m .rax).toNat ∧ st.data.status.zf = true ∧
          (∀ r, reg st.data r = reg m r) ∧ SameOutside m.dmem st.data.dmem (InRange dtorsAt 8) ∧
          WordAt st.data.dmem dtorsAt 8 (reg m .rdi).toNat) ∨
        (wordOf m.dmem dtorsAt 8 ≠ (reg m .rax).toNat ∧ st.data.status.zf = false ∧
          st.data.dmem = m.dmem ∧ reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem dtorsAt 8) ∧
          ∀ r, r ≠ .rax → reg st.data r = reg m r)) := by
  obtain ⟨hwf, hm⟩ := envD_ok hnw hmap
  have hnw8 : dtorsAt.toNat + 8 ≤ 2 ^ 64 := hnw
  have hk := Cfg.placed_infix hp casD_at
  have hz : 0 < Host.layout.size (k + 30) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  have hlt := wordOf_lt_pow m.dmem dtorsAt 8
  -- the condition: RAX is the word
  have hc : casR.2.2.eval (envC m dtorsAt) = (reg m .rax == BitVec.ofNat 64 (wordOf m.dmem dtorsAt 8)) := by
    rw [casR_ok.2.2]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envC_load hmap]
    rfl
  have hreg : ∀ (S : SState) (st : MachineState), Match (envC m dtorsAt) S st.data → ∀ r,
      S.reg r = tCas.reg r → reg st.data r = reg m r := fun S st hs r hr ↦ by
    obtain ⟨v, hv⟩ : ∃ v, tCas.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hs.regs r v (hr.trans hv)).trans (hm.regs r v hv).symm
  refine Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ((step1Acc_of_interp hk hz (ok_lockCmpxchgFork ⟨Host.addrOf (k + 30), Host.addrOf (k + 30 + 1)⟩
      hwf.toWFRo hm casR_eq)).post ?_)
  · obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ProverAsm.Runtime.LibcWitness.inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr
  · obtain ⟨r, b, n, hr, -, i, hi, rfl, -⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ProverAsm.Runtime.LibcWitness.inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr
  rintro st ⟨⟨hs, hq⟩ | ⟨hs, hq⟩, hpc⟩
  · rw [hc, beq_iff_eq] at hq
    have hw : wordOf m.dmem dtorsAt 8 = (reg m .rax).toNat := by
      rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine ⟨hpc, hs.df, .inl ⟨hw, hs.flags.2.1 _ casR_ok.1.2, fun r ↦ hreg _ _ hs r (casR_regs r).1,
      fun q hq ↦ ?_, ?_⟩⟩
    · refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw', b, sz, hb', hlo, hhi⟩ ↦ hq ?_
      rw [casR_ok.1.1, List.mem_singleton] at hw'
      subst hw'
      cases hb'
      rw [inRange_iff hnw8]
      exact ⟨by simpa using hlo, by simpa using hhi⟩
    · have h := wordAt_of_write hs (r := 0) (b := dtorsAt) (sz := 8) rfl (o := 0) (n := 8)
        (by decide) (v := .reg .rdi) (by rw [casR_ok.1.1]; decide) (x := (reg m .rdi).toNat)
        (Nat.mod_eq_of_lt ((BitVec.isLt _).trans_eq (by norm_num)))
      rwa [BitVec.add_zero] at h
  · rw [hc] at hq
    have hne : wordOf m.dmem dtorsAt 8 ≠ (reg m .rax).toNat := fun he ↦ by
      rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
      simp at hq
    refine ⟨hpc, hs.df, .inr ⟨hne, hs.flags.2.1 _ casR_ok.2.1.2.2, hs.dmem_eq hwf casR_ok.2.1.2.1,
      (hs.regs .rax _ casR_ok.2.1.1).trans (envC_load hmap), fun r hr ↦ hreg _ _ hs r ((casR_regs r).2 hr)⟩⟩

end

end ProverAsm.Threads.Start.LazyInit
