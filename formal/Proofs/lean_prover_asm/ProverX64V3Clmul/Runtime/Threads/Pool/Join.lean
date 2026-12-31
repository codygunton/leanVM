module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# A worker's join of a dispatch, one step from any memory (threads, step 2)

The worker's loop (`Closure0Closure1Closure12.code`) joins a dispatch by `lock cmpxchgq %rcx, 256(%r14)` (directive
201): where the entry word still holds RAX (the value the worker read, its closed bit clear) it takes RCX (that value
plus one) and ZF is set; else RAX takes the word, memory is as it was and ZF is clear. Every worker and the
dispatcher write the entry word, so the step is taken from whatever memory it finds. The symbolic executor does not
step it (`stepD` forks a `lock cmpxchg` whose success is not known): `stepCmpxchg` gives both states and the
condition, `ok_lockCmpxchgFork` (Kraken's semantics of `cmpxchg`) the machine step to one of them.

- `join201`: from any memory in which the entry word is data, either the word was RAX, now is RCX, ZF set, nothing
  else changed; or it was not RAX, memory unchanged, RAX the word, ZF clear. With `balance_join`
  (`Pool/Balance.lean`) the first case keeps the balance of joins.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads.DrainWalk
open ProverAsm.Runtime.LibcWitness (inRange_ofNat wordAt_of_write)

@[expose] public section

/-- The join's address, `256(%r14)`. -/
def joinAddr : AddrExpr := { base := some (.reg .r14), idx := none, disp := .int64 256 }

/-- `lock cmpxchgq %rcx, 256(%r14)`, the join (directive 201). -/
def joinD : Directive := .instr (.regular .W64 .W64 (.lock (.cmpxchg (.low .rcx .W64)) joinAddr))

/-- At the join: the entry word alone, R14 256 bytes below it. -/
def tJoin : SState := init [8] [(.r14, .ptr 0 (-256))]

/-- The states after the join, if it succeeds and if not, and the condition. -/
def joinR : SState × SState × SBool := (stepCmpxchg joinD tJoin).getD (init [], init [], .lit false)

/-- The entry word, 256 bytes into the pool at `p`. -/
abbrev entryAt (p : BitVec 64) : BitVec 64 := p + 256#64

theorem joinD_at : Closure0Closure1Closure12.code[201]? = some joinD := by decide +kernel

theorem joinR_eq : stepCmpxchg joinD tJoin = some (joinR.1, joinR.2.1, joinR.2.2) := by decide +kernel

theorem joinR_ok : (joinR.1.mem = [⟨0, 0, 8, .reg .rcx⟩] ∧ joinR.1.flags.zf = some (.lit true)) ∧
    (joinR.2.1.reg .rax = some (.load 0 0 8) ∧ joinR.2.1.mem = [] ∧ joinR.2.1.flags.zf = some (.lit false)) ∧
    joinR.2.2 = .cmp .eq .W64 (.reg .rax) (.load 0 0 8) := by decide +kernel

theorem joinR_regs (r : Reg64) : joinR.1.reg r = tJoin.reg r ∧ (r ≠ .rax → joinR.2.1.reg r = tJoin.reg r) := by
  cases r <;> exact ⟨by decide +kernel, fun h ↦ by first | exact absurd rfl h | decide +kernel⟩

end

public section

variable [Host] {k : Nat} {m : MachineData} {p : BitVec 64}

/-- The entry word's environment is well formed and describes `m` from `tJoin`. -/
theorem envJ_ok (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (entryAt p) 8) :
    (envC m (entryAt p)).WF ∧ Match (envC m (entryAt p)) tJoin m := by
  refine ⟨Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · unfold NoWrap poolBytes at *
    bv_omega
  · show reg m .r14 = entryAt p + BitVec.ofInt 64 (-256)
    rw [hb, BitVec.add_assoc, show (256#64 : BitVec 64) + BitVec.ofInt 64 (-256) = 0#64 by decide, BitVec.add_zero]

/-- **A worker's join** (`lock cmpxchgq %rcx, 256(%r14)`, directive 201), from any memory in which the entry word is
data: where it held RAX it now holds RCX, ZF is set and nothing else changed; where not, memory is as it was, RAX
holds the word, ZF is clear and the other registers are as they were. The direction flag is kept either way. -/
theorem join201 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (entryAt p) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 201)⟩ fun st ↦
      st.pc = Host.addrOf (k + 201 + 1) ∧ st.data.df = m.df ∧
      ((wordOf m.dmem (entryAt p) 8 = (reg m .rax).toNat ∧ st.data.status.zf = true ∧
          (∀ r, reg st.data r = reg m r) ∧ SameOutside m.dmem st.data.dmem (InRange (entryAt p) 8) ∧
          WordAt st.data.dmem (entryAt p) 8 (reg m .rcx).toNat) ∨
        (wordOf m.dmem (entryAt p) 8 ≠ (reg m .rax).toNat ∧ st.data.status.zf = false ∧
          st.data.dmem = m.dmem ∧ reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem (entryAt p) 8) ∧
          ∀ r, r ≠ .rax → reg st.data r = reg m r)) := by
  obtain ⟨hwf, hm⟩ := envJ_ok hb hnw hmap
  have hnw8 : (entryAt p).toNat + 8 ≤ 2 ^ 64 := by
    unfold NoWrap poolBytes at *
    bv_omega
  have hk := Cfg.placed_infix hp joinD_at
  have hz : 0 < Host.layout.size (k + 201) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  have hlt := wordOf_lt_pow m.dmem (entryAt p) 8
  -- the condition: RAX is the word
  have hc : joinR.2.2.eval (envC m (entryAt p)) = (reg m .rax == BitVec.ofNat 64 (wordOf m.dmem (entryAt p) 8)) := by
    rw [joinR_ok.2.2]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envC_load hmap]
    rfl
  have hreg : ∀ (S : SState) (st : MachineState), Match (envC m (entryAt p)) S st.data → ∀ r,
      S.reg r = tJoin.reg r → reg st.data r = reg m r := fun S st hs r hr ↦ by
    obtain ⟨v, hv⟩ : ∃ v, tJoin.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hs.regs r v (hr.trans hv)).trans (hm.regs r v hv).symm
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((step1Acc_of_interp hk hz (ok_lockCmpxchgFork ⟨Host.addrOf (k + 201), Host.addrOf (k + 201 + 1)⟩
      hwf.toWFRo hm joinR_eq)).post ?_)
  rintro st ⟨⟨hs, hq⟩ | ⟨hs, hq⟩, hpc⟩
  · rw [hc, beq_iff_eq] at hq
    have hw : wordOf m.dmem (entryAt p) 8 = (reg m .rax).toNat := by
      rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine ⟨hpc, hs.df, .inl ⟨hw, hs.flags.2.1 _ joinR_ok.1.2, fun r ↦ hreg _ _ hs r (joinR_regs r).1,
      fun q hq ↦ ?_, ?_⟩⟩
    · refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw', b, sz, hb', hlo, hhi⟩ ↦ hq ?_
      rw [joinR_ok.1.1, List.mem_singleton] at hw'
      subst hw'
      cases hb'
      rw [inRange_iff hnw8]
      exact ⟨by simpa using hlo, by simpa using hhi⟩
    · have h := wordAt_of_write hs (r := 0) (b := entryAt p) (sz := 8) rfl (o := 0) (n := 8)
        (by decide) (v := .reg .rcx) (by rw [joinR_ok.1.1]; decide) (x := (reg m .rcx).toNat)
        (Nat.mod_eq_of_lt ((BitVec.isLt _).trans_eq (by norm_num)))
      rwa [BitVec.add_zero] at h
  · rw [hc] at hq
    have hne : wordOf m.dmem (entryAt p) 8 ≠ (reg m .rax).toNat := fun he ↦ by
      rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
      simp at hq
    refine ⟨hpc, hs.df, .inr ⟨hne, hs.flags.2.1 _ joinR_ok.2.1.2.2, hs.dmem_eq hwf joinR_ok.2.1.2.1,
      (hs.regs .rax _ joinR_ok.2.1.1).trans (envC_load hmap), fun r hr ↦ hreg _ _ hs r ((joinR_regs r).2 hr)⟩⟩

end

end ProverAsm.Threads.Pool
