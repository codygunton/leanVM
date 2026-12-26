module

public import ProverAsm.Runtime.X64.Worker.Kit

/-!
# The start's functions: stack, values, atomic instructions

- `Stk M m n`: the `n` bytes of stack below RSP and the return address are the thread's (`Stk.down`: at a lower RSP);
- the values of the walks' conditions at 32 bits, and a word's value where a walk loads it;
- `lock_step`, `cmpxchg_step`: an atomic instruction at directive `i`, as the pool's `AtomicAt` and one machine step to
  the state the symbolic executor gives (`lockAt`, `cmpxchgAt`).
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open Kraken.X64 (Operation)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

@[expose] public section

/-- **The thread's stack at a call's entry** `m`: `n` bytes below RSP and the return address, all of them its own; RSP
`8` modulo `16`. -/
structure Stk (M : BitVec 64 → Prop) (m : MachineData) (n : Nat) : Prop where
  le : n ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  align : (rspOf m).toNat % 16 = 8
  own : ∀ q, scratchRet m n q → M q

/-- A `lock`-prefixed instruction at directive `i` that the symbolic executor steps: the state after it, the address and
the width of its operand. -/
def lockAt (code : List Directive) (i : Nat) (S : SState) : Option (SState × Sym × Nat) :=
  match code[i]? with
  | some (.instr (.regular .W64 w (.lock op a))) =>
    match stepOp (.lock op a : Operation w) S with
    | some (S', .fall) => (S.addr a).map fun x ↦ (S', x, w.bytes)
    | _ => none
  | _ => none

/-- A `lock cmpxchg` at directive `i`: the states after it where it stored and where it did not, the condition of the
first, the address and the width of its operand. -/
def cmpxchgAt (code : List Directive) (i : Nat) (S : SState) : Option (SState × SState × SBool × Sym × Nat) :=
  match code[i]? with
  | some (.instr (.regular .W64 w (.lock (.cmpxchg src) a))) =>
    (Step.lockCmpxchgFork (w := w) src a S).bind fun r ↦ (S.addr a).map fun x ↦ (r.1, r.2.1, r.2.2, x, w.bytes)
  | _ => none

end

public section

/-! ## The stack -/

/-- **The stack at a lower RSP**: `S` bytes below it, and the word at it, are the thread's. -/
theorem Stk.down {M : BitVec 64 → Prop} {m0 m : MachineData} {n j S : Nat} (h : Stk M m0 n)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S ≤ n) :
    S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ ∀ q, scratchRet m S q → M q := by
  have h1 := h.le
  have h2 := h.top
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  refine ⟨by omega, by omega, fun q hq ↦ h.own q ?_⟩
  rw [scratchRet_iff (by omega) (by omega), hn] at hq
  rw [scratchRet_iff h1 h2]
  omega

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem eq64 : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp

theorem not_eval {c : SBool} : (SBool.not c).eval env = !c.eval env := by simp only [SBool.eval]

/-- A test of a value's low half against zero. -/
theorem zero32 :
    (SBool.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0)).eval env = decide ((a.eval env).setWidth 32 = 0#32) := by
  have h : (((a.eval env).setWidth 32 &&& (a.eval env).setWidth 32).setWidth 64).setWidth 32 =
      (a.eval env).setWidth 32 := by
    rw [BitVec.and_self]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
  have h' : (SBool.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0)).eval env =
      (((((a.eval env).setWidth 32 &&& (a.eval env).setWidth 32).setWidth 64).setWidth 32) == (0#64).setWidth 32) := rfl
  rw [h', h, Bool.eq_iff_iff]
  simp

omit [Kraken.Labels] in
/-- A value whose low half is not zero is not zero. -/
theorem ne_of_low {x : BitVec 64} (h : x.setWidth 32 ≠ 0#32) : x ≠ 0#64 := fun h0 ↦ h (by rw [h0]; rfl)

/-- A branch on a value's low half that is not taken. -/
theorem dead32 (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0))).eval env = true)
    (h0 : (a.eval env).setWidth 32 = 0#32) : False := by
  rw [not_eval, zero32, decide_eq_true h0] at h
  cases h

/-- A branch on a value's low half that is taken. -/
theorem is32 (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0))).eval env = false) :
    (a.eval env).setWidth 32 = 0#32 := by
  rw [not_eval, zero32, Bool.not_eq_false'] at h
  exact of_decide_eq_true h

/-- The low half of a value, zero-extended. -/
theorem trunc32 : (Sym.un .trunc .W32 a).eval env = ((a.eval env).setWidth 32).setWidth 64 := rfl

end

/-- The return address's word. -/
theorem wordAt_ret {m : MachineData} (hm : Mapped m.dmem (rspOf m) 8) :
    WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  have h := Hrk.wordAt_self hm
  have hl : wordOf m.dmem (rspOf m) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow m.dmem (rspOf m) 8) (by decide)
  have hr : (retOf m).toBitVec = BitVec.ofNat 64 (wordOf m.dmem (rspOf m) 8) := by
    rw [retOf_eq_word, word_of_wordAt h]
    rfl
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  exact h

/-! ## Atomic instructions -/

section
variable [Host] {code : List Directive} {k i n : Nat} {env : Env} {S S' St Sf : SState} {x : Sym} {c : SBool}
  {st : MachineState}

/-- **A `lock`-prefixed instruction**: the machine is about to make an atomic access of its operand, and one step takes
it to the state the executor gives. -/
theorem lock_step (hp : NativeRustcX64.Placed code k) (h : lockAt code i S = some (S', x, n)) (hwf : env.WFRo)
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    AtomicAt Host.exe [(x.eval env, n)] st ∧
      step1 Host.exe st fun s ↦ Match env S' s.data ∧ s.pc = Host.addrOf (k + i + 1) := by
  unfold lockAt at h
  split at h
  · rename_i w op a hi
    split at h
    · rename_i S'' hs
      obtain ⟨x', hx, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hd : Host.prog[k + i]? = some (.instr (.regular .W64 w (.lock op a))) := hp.1.getElem?_of hi rfl
      refine ⟨⟨k + i, _, _, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm, _,
        List.mem_singleton_self _, ?_⟩, ?_⟩
      · exact ⟨rfl, hm.addr hx _⟩
      · have hdp : [Kraken.Directive.instr (.regular .W64 w (.lock op a))].IsInfixAt Host.prog (k + i) :=
          List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
            obtain rfl : j = 0 := by simpa using hj
            exact hd
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        subst hpc
        exact stepOp_step1 hdp hwf hm hs nofun
    · cases h
  · cases h

/-- **A `lock cmpxchg`**, either way. -/
theorem cmpxchg_step (hp : NativeRustcX64.Placed code k) (h : cmpxchgAt code i S = some (St, Sf, c, x, n))
    (hwf : env.WFRo)
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    AtomicAt Host.exe [(x.eval env, n)] st ∧
      step1 Host.exe st fun s ↦
        ((Match env St s.data ∧ c.eval env = true) ∨ (Match env Sf s.data ∧ c.eval env = false)) ∧
          s.pc = Host.addrOf (k + i + 1) := by
  unfold cmpxchgAt at h
  split at h
  · rename_i w src a hi
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x', hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r1, r2, r3⟩ := r
    cases he
    have hd : Host.prog[k + i]? = some (.instr (.regular .W64 w (.lock (.cmpxchg src) a))) := hp.1.getElem?_of hi rfl
    refine ⟨⟨k + i, _, _, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm, _,
      List.mem_singleton_self _, ?_⟩, ?_⟩
    · exact ⟨rfl, hm.addr hx _⟩
    · have hdp : [Kraken.Directive.instr (.regular .W64 w (.lock (.cmpxchg src) a))].IsInfixAt Host.prog (k + i) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
          obtain rfl : j = 0 := by simpa using hj
          exact hd
      obtain ⟨d, pc⟩ := st
      simp only at hpc
      subst hpc
      exact step1_of_interp hdp (ok_lockCmpxchgFork ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm hr).all
  · cases h

end

end

end ProverAsm.Runtime.Worker
