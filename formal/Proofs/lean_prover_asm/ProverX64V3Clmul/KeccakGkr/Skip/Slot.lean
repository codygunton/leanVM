module

public import ProverX64V3Clmul.KeccakGkr.Skip.Entry
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# Closure1's slot (x86-64)

After `__tls_get_addr` (`b3`), Closure1 takes the worker's chunk of the slots (`Chunks::get`, one
slot each: `b3`, whose empty chunk panics), the worker's slot and the task closure (`b4`), and
either initializes an empty slot (`b7`) or, on a full one, runs the claim's tasks (`b43`) when the
claim is not empty and returns (`b135`) when it is (`b5`, `b6`). No block writes memory.

- `SlotIn`: what the blocks read, in memory `d`, with the frame at `F`.
- `slot_run`: from `b3` to `b7` (empty slot), `b43` or `b135` (full slot).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro load_eq_wordOf pc_cond_false pc_cond_true)

@[expose] public section

/-- **What the slot's blocks read** in `d`: the frame's `33896` bytes from `F - 8` and the claim's
end `stop` at `F + 248`; the view `[slots, 1, T]`, the closure `[view, run]`, the task closure
`fold` at `run + 16`, the worker `w < T` at `E.cell`, the worker's slot's `32` bytes; each mapped,
none wrapping around, and the frame apart from the others. -/
structure SlotIn (E : SkipEnv) (T w stop : Nat) (F : BitVec 64) (d : DataMem) : Prop where
  frM : Mapped d (F - 8#64) 33896
  frN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64
  stop : WordAt d (F + 248#64) 8 stop
  view : WordAt d E.view 8 E.slots.toNat ∧ WordAt d (E.view + 8#64) 8 1 ∧
    WordAt d (E.view + 16#64) 8 T
  viewM : Mapped d E.view 24
  viewN : NoWrap E.view 24
  run : WordAt d (E.env + 8#64) 8 E.run.toNat
  envM : Mapped d E.env 16
  envN : NoWrap E.env 16
  fold : WordAt d (E.run + 16#64) 8 E.fold.toNat
  runM : Mapped d E.run 24
  runN : NoWrap E.run 24
  cell : WordAt d E.cell 8 w
  cellN : NoWrap E.cell 8
  wT : w < T
  T64 : T < 2 ^ 64
  slotM : Mapped d (slotAddr E w) 32
  slotN : NoWrap (slotAddr E w) 32
  apart : ∀ p, InRange (F - 8#64) 33896 p → ¬ InRange E.view 24 p ∧ ¬ InRange E.env 16 p ∧
    ¬ InRange E.run 24 p ∧ ¬ InRange E.cell 8 p ∧ ¬ InRange (slotAddr E w) 32 p

end

public section
variable [Host] {C : Conf} {k : Nat}

theorem b3_at (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by decide)
theorem b4_at (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by decide)
theorem b5_at (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by decide)
theorem b6_at (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by decide)

theorem label_4_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_4" = Host.addrOf (k + b7Offset) :=
  hp.label (j := b7Offset) (by decide +kernel)
theorem label_45_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_45" = Host.addrOf (k + b43Offset) :=
  hp.label (j := b43Offset) (by decide +kernel)
theorem label_157_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_157" = Host.addrOf (k + b135Offset) :=
  hp.label (j := b135Offset) (by decide +kernel)

omit [Host] in
/-- A word, as an environment's load of it. -/
theorem load_of_word [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {l o : Nat} {x : Nat}
    (hb : env.regions[r]? = some (b, l)) (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 x) :
    env.load r o 8 = BitVec.ofNat 64 x := by
  have hbase : env.base r = b := by simp [Env.base, hb]
  rw [load_eq_wordOf, hbase, hw.2]

omit [Host] in
theorem slotA_eq (E : SkipEnv) (w : Nat) :
    E.slots + (BitVec.ofNat 64 w <<< 7) = slotAddr E w := by
  unfold slotAddr
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm 128 w, show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod]


omit [Host] in
/-- A run from `fS` that keeps every register of `fS`. -/
theorem fS_keep [Kraken.Labels] {F : BitVec 64} {env : Env} {S' : SState} {m m' : MachineData}
    (henv : env = Env.ofMachine m [(F - 8#64, 33896)]) (hrsp : rspOf m = F)
    (hm : Match env S' m') (hk : ∀ r, S'.reg r = fS.reg r) : ∀ r, reg m' r = reg m r := by
  subst henv
  intro r
  by_cases hr : r = .rsp
  · subst hr
    rw [NativeRustcX64.reg, hm.regs .rsp _ ((hk _).trans rfl)]
    show F - 8#64 + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = 8#64 from BitVec.ofInt_natCast 64 8, BitVec.sub_add_cancel]
    exact hrsp.symm
  · have : fS.reg r = some (.reg r) := by
      cases r <;> first | rfl | exact absurd rfl hr
    rw [NativeRustcX64.reg, hm.regs r _ ((hk r).trans this)]
    rfl

/-- **The claim's start against its end** (`b5`, `b6`): from `b5`, RDI the start and the end
`stop` at `F + 248`, to `b43` when the start is below the end and to `b135` when not; registers,
memory and the direction flag unchanged. -/
theorem claim_test (hp : Placed code k) {F : BitVec 64} {stop : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hstop : WordAt st.data.dmem (F + 248#64) 8 stop) (hCF : ∀ p, InRange (F - 8#64) 33896 p → C.Rd p ∧ C.Wr p) :
    Eventually C.tr (fun st' ↦ st'.data.dmem = st.data.dmem ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      st'.pc = (if (reg st.data .rdi).toNat < stop then Host.addrOf (k + b43Offset)
        else Host.addrOf (k + b135Offset))) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  let env5 : Env := Env.ofMachine st.data [(F - 8#64, 33896)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
    trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm5 : Match env5 fS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
    exact hrsp
  have hstop64 : stop < 2 ^ 64 := hstop.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  have hl5 : env5.load 0 256 8 = BitVec.ofNat 64 stop :=
    load_of_word rfl (by
      rw [show F - 8#64 + BitVec.ofNat 64 256 = F + 248#64 by bv_omega]
      exact hstop)
  have hlt : (reg st.data .rdi).ult (BitVec.ofNat 64 stop) = decide ((reg st.data .rdi).toNat < stop) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64]
  obtain ⟨hx5, hmem5, hk5⟩ := q5_out
  refine exec_atCF (b5_at hp) q5.run hwf5 (fun _ h ↦ by rw [hx5] at h; cases h)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc hm5
    fun st3 hm3 hpc3 ↦ ?_
  rw [hx5] at hpc3
  have hreg3 := fS_keep rfl hrsp hm3 fun r ↦ hk5 r (mem_allRegs r)
  have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq hwf5 hmem5
  by_cases hs : (reg st.data .rdi).toNat < stop
  · refine .done _ ⟨hd3, hreg3, hm3.df, ?_⟩
    simp only [hs, ↓reduceIte]
    rw [← label_45_eq hp]
    refine pc_cond_true hpc3 ?_
    show (reg st.data .rdi).ult (env5.load 0 256 8) = true
    rw [hl5, hlt]
    simp [hs]
  · -- An empty claim: `b6`, to the return.
    have hpc3 : st3.pc = Host.addrOf (k + b6Offset) := by
      refine (pc_cond_false hpc3 ?_).trans (by rw [Nat.add_assoc, b5_next])
      show (reg st.data .rdi).ult (env5.load 0 256 8) = false
      rw [hl5, hlt]
      simp [hs]
    let env6 : Env := Env.ofMachine st3.data [(F - 8#64, 33896)]
    have hwf6 : env6.WF := Env.wf_of ⟨⟨show Mapped st3.data.dmem (F - 8#64) 33896 by rw [hd3]; exact hfrM,
      show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hrsp3 : rspOf st3.data = F := (hreg3 .rsp).trans hrsp
    have hm6 : Match env6 fS st3.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show reg st3.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp3
    obtain ⟨hx6, hmem6, hk6⟩ := q6_out
    refine exec_atCF (b6_at hp) q6.run hwf6 (fun _ h ↦ by rw [hx6] at h; cases h)
      (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc3 hm6
      fun st4 hm4 hpc4 ↦ ?_
    rw [hx6] at hpc4
    have hreg4 := fS_keep rfl hrsp3 hm4 fun r ↦ hk6 r (mem_allRegs r)
    refine .done _ ⟨(hm4.dmem_eq hwf6 hmem6).trans hd3, fun r ↦ (hreg4 r).trans (hreg3 r),
      hm4.df.trans hm3.df, ?_⟩
    simp only [hs, ↓reduceIte]
    exact hpc4.trans (label_157_eq hp)

/-- **The worker's slot** (`b3` to `b6`): from `b3` after `__tls_get_addr`, RAX the thread's block
(`WORKER_ID` at RAX plus its `@DTPOFF`): the worker's chunk is not empty; R12 the worker's slot, R13
the task closure, RCX `run`, RDI the claim's start (R14); to `b7` on an empty slot, else to `b43`
when the claim's start is below its end and to `b135` when not. Memory unchanged. -/
theorem slot_run (hp : Placed code k) {E : SkipEnv} {T w stop : Nat} {F : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hin : SlotIn E T w stop F st.data.dmem) (hrsp : rspOf st.data = F)
    (hrbx : reg st.data .rbx = E.view) (hr15 : reg st.data .r15 = E.env)
    (hrax : reg st.data .rax + (Kraken.label! dtpoffL).toBitVec = E.cell)
    (hCF : ∀ p, InRange (F - 8#64) 33896 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, InRange E.view 24 p ∨ InRange E.env 16 p ∨ InRange E.run 24 p ∨ InRange E.cell 8 p ∨ InRange (slotAddr E w) 32 p → C.Rd p) :
    Eventually C.tr (fun st' ↦ st'.data.dmem = st.data.dmem ∧ rspOf st'.data = F ∧
      reg st'.data .rbx = E.view ∧ reg st'.data .r15 = E.env ∧
      reg st'.data .r14 = reg st.data .r14 ∧ reg st'.data .rdi = reg st.data .r14 ∧
      reg st'.data .r12 = slotAddr E w ∧ reg st'.data .r13 = E.fold ∧ reg st'.data .rcx = E.run ∧
      (∀ r ∈ [Reg64.rbp, .rsi, .r8, .r9, .r10, .r11], reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df ∧
      ((st'.pc = Host.addrOf (k + b7Offset) ∧ ¬ SlotFull st.data.dmem E w) ∨
       (SlotFull st.data.dmem E w ∧ st'.pc = (if (reg st.data .r14).toNat < stop then
         Host.addrOf (k + b43Offset) else Host.addrOf (k + b135Offset))))) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  have hFn := hin.frN
  have hwT := hin.wT
  have hT := hin.T64
  -- The frame apart from each region the blocks read.
  have hap : ∀ {b : BitVec 64} {n : Nat}, 0 < n → n < 2 ^ 64 →
      (∀ p, InRange (F - 8#64) 33896 p → ¬ InRange b n p) → Apart (F - 8#64) 33896 b n :=
    fun hn hn' h ↦ apart_of_not_inRange (by omega) (by decide) hn fun i hi hp ↦
      h _ hp (ProverX64V3Clmul.Runtime.inRange_add hn' hi)
  -- `b3`: the worker's chunk.
  let env3 : Env := { Env.ofMachine st.data [(F - 8#64, 33896), (E.view, 24), (E.cell, 8)] with
    roRegions := [1, 2] }
  have hwf3 : env3.WFRo := by
    refine Env.wf_of_ro ⟨⟨hin.frM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
      ⟨hin.viewM, hin.viewN⟩, ⟨hin.cell.1, hin.cellN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env3, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env3, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;>
      simp only [env3, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).1
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).2.2.2.1
  have hm3 : Match env3 b3S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp
    · show reg st.data .rbx = E.view + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hrbx]
    · show reg st.data .rax + (Kraken.Labels.label! dtpoffL).toBitVec = E.cell + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hrax]
  have hl3T : env3.load 1 16 8 = BitVec.ofNat 64 T := load_of_word rfl hin.view.2.2
  have hl31 : env3.load 1 8 8 = 1#64 := load_of_word rfl hin.view.2.1
  have hl3w : env3.load 2 0 8 = BitVec.ofNat 64 w :=
    load_of_word rfl (by rw [BitVec.add_zero]; exact hin.cell)
  obtain ⟨hx3, hmem3, hrax3, hrbx3, hrsp3, hk3⟩ := q3_out
  refine exec_atC (b3_at hp) q3.run hwf3 (fun _ h ↦ by rw [hx3] at h; cases h)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩,
      ⟨wr_all (fun p h ↦ hCr p (.inl h)) (Nat.le_refl _) (by decide), .inl (by simp [env3])⟩, ⟨wr_all (fun p h ↦ hCr p (.inr (.inr (.inr (.inl h))))) (Nat.le_refl _) (by decide), .inl (by simp [env3])⟩, trivial⟩) hpc hm3
    fun st1 hm1 hpc1 ↦ ?_
  rw [hx3] at hpc1
  have hw64 : w % 2 ^ 64 = w := Nat.mod_eq_of_lt (by omega)
  have hT64 : T % 2 ^ 64 = T := Nat.mod_eq_of_lt hT
  have hrem : (BitVec.ofNat 64 T - BitVec.ofNat 64 w * 1#64).toNat = T - w := by
    rw [BitVec.mul_one, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hw64, hT64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, hw64, hT64]
  have hpc1 : st1.pc = Host.addrOf (k + b4Offset) := by
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b3_next])
    have hlt : (BitVec.ofNat 64 T - BitVec.ofNat 64 w * 1#64).ult 1#64 = false := by
      rw [BitVec.ult, hrem]
      simp
      omega
    have hmin : minS.eval env3 = 1#64 := by
      simp only [minS, remS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        hl3T, hl31, hl3w, hlt, Bool.not_false, ↓reduceIte]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hmin]
    decide
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf3 hmem3
  have hreg1 : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rsp →
      reg st1.data r = reg st.data r := fun r h1 h2 h3 h4 h5 ↦ by
    rw [NativeRustcX64.reg, hm1.regs r _ (hk3 r (mem_allRegs r) h1 h2 h3 h4 h5)]
    rfl
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 w := by
    rw [NativeRustcX64.reg, hm1.regs .rax _ hrax3]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl3w, hl31, BitVec.mul_one]
  have hrsp1 : reg st1.data .rsp = F := by
    rw [NativeRustcX64.reg, hm1.regs .rsp _ hrsp3]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  have hrbx1 : reg st1.data .rbx = E.view := by
    rw [NativeRustcX64.reg, hm1.regs .rbx _ hrbx3]
    show E.view + BitVec.ofInt 64 0 = E.view
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  -- `b4`: the worker's slot and the task closure.
  let env4 : Env := { Env.ofMachine st1.data [(F - 8#64, 33896), (E.view, 24), (E.env, 16),
    (E.run, 24), (slotAddr E w, 32)] with roRegions := [1, 2, 3, 4] }
  have hwf4 : env4.WFRo := by
    rw [← hd1] at hin
    refine Env.wf_of_ro ⟨⟨hin.frM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
      ⟨hin.viewM, hin.viewN⟩, ⟨hin.envM, hin.envN⟩, ⟨hin.runM, hin.runN⟩,
      ⟨hin.slotM, hin.slotN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env4, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env4, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [env4, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).1
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).2.1
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).2.2.1
    · exact hap (by decide) (by decide) fun p h ↦ (hin.apart p h).2.2.2.2
  have hin1 : SlotIn E T w stop F st1.data.dmem := by rw [hd1]; exact hin
  have hl4run : env4.load 2 8 8 = E.run := by
    rw [load_of_word rfl hin1.run, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl4slots : env4.load 1 0 8 = E.slots := by
    rw [load_of_word rfl (by rw [BitVec.add_zero]; exact hin1.view.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hslotA : slotA.eval env4 = slotAddr E w := by
    simp only [slotA, Sym.eval, BinOp.apply, low_W64, ext_W64, hl4slots]
    rw [show env4.regs .rax = BitVec.ofNat 64 w from hrax1, ← slotA_eq]
    simp [shiftCount, shiftMask, low, Width.bits]
  have hm4 : Match env4 b4S st1.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, trivial⟩
    · show reg st1.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp1
    · show reg st1.data .rbx = E.view + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hrbx1]
    · show reg st1.data .r15 = E.env + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero,
        hreg1 .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hr15]
    · show env4.load 2 8 8 = E.run + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hl4run]
    · show slotA.eval env4 = slotAddr E w + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hslotA]
  obtain ⟨hx4, hmem4, hrcx4, hrdi4, hr124, hr134, hrbx4, hrsp4, hr154, hk4⟩ := q4_out
  refine exec_atC (b4_at hp) q4.run hwf4 (fun _ h ↦ by rw [hx4] at h; cases h)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩,
      ⟨wr_all (fun p h ↦ hCr p (.inl h)) (Nat.le_refl _) (by decide), .inl (by simp [env4])⟩,
      ⟨wr_all (fun p h ↦ hCr p (.inr (.inl h))) (Nat.le_refl _) (by decide), .inl (by simp [env4])⟩,
      ⟨wr_all (fun p h ↦ hCr p (.inr (.inr (.inl h)))) (Nat.le_refl _) (by decide), .inl (by simp [env4])⟩,
      ⟨wr_all (fun p h ↦ hCr p (.inr (.inr (.inr (.inr h))))) (Nat.le_refl _) (by decide), .inl (by simp [env4])⟩, trivial⟩) hpc1 hm4
    fun st2 hm2 hpc2 ↦ ?_
  rw [hx4] at hpc2
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq_ro hwf4 hmem4).trans hd1
  have hreg2 : ∀ r ∈ [Reg64.rbp, .rsi, .r8, .r9, .r10, .r11, .r14], reg st2.data r = reg st.data r := by
    intro r hr
    have hne : r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsp ∧ r ≠ .r12 ∧
        r ≠ .r13 ∧ r ≠ .r15 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hne
    rw [NativeRustcX64.reg, hm2.regs r _ (hk4 r (mem_allRegs r) h1 h2 h3 h4 h5 h6 h7 h8 h9)]
    exact hreg1 r h1 h2 h3 h4 h6
  have hrsp2 : rspOf st2.data = F := by
    show reg st2.data .rsp = F
    rw [NativeRustcX64.reg, hm2.regs .rsp _ hrsp4]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  have hrbx2 : reg st2.data .rbx = E.view := by
    rw [NativeRustcX64.reg, hm2.regs .rbx _ hrbx4]
    show E.view + BitVec.ofInt 64 0 = E.view
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hr152 : reg st2.data .r15 = E.env := by
    rw [NativeRustcX64.reg, hm2.regs .r15 _ hr154]
    show E.env + BitVec.ofInt 64 0 = E.env
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hrdi2 : reg st2.data .rdi = reg st.data .r14 := by
    rw [NativeRustcX64.reg, hm2.regs .rdi _ hrdi4]
    exact hreg1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr122 : reg st2.data .r12 = slotAddr E w := by
    rw [NativeRustcX64.reg, hm2.regs .r12 _ hr124]
    exact hslotA
  have hr132 : reg st2.data .r13 = E.fold := by
    rw [NativeRustcX64.reg, hm2.regs .r13 _ hr134]
    show env4.load 3 16 8 = E.fold
    rw [load_of_word rfl hin1.fold, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrcx2 : reg st2.data .rcx = E.run := by
    rw [NativeRustcX64.reg, hm2.regs .rcx _ hrcx4]
    exact hl4run
  have hdf2 : st2.data.df = st.data.df := hm2.df.trans hm1.df
  have hcap : env4.load 4 8 8 = wordAt st.data.dmem (slotAddr E w + 8#64) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf st1.data.dmem (slotAddr E w + BitVec.ofNat 64 8) 8) = _
    rw [hd1]
    rfl
  have hsub : ∀ {r : Reg64}, r ∈ [Reg64.rbp, .rsi, .r8, .r9, .r10, .r11] →
      r ∈ [Reg64.rbp, .rsi, .r8, .r9, .r10, .r11, .r14] := fun hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h <;> simp [h]
  by_cases hfull : SlotFull st.data.dmem E w
  · -- A full slot: `b5`, the claim's start against its end.
    have hpc2 : st2.pc = Host.addrOf (k + b5Offset) := by
      refine (pc_cond_false hpc2 ?_).trans (by rw [Nat.add_assoc, b4_next])
      simp only [SBool.eval, CmpOp.apply, Sym.eval, hcap]
      simpa [SlotFull] using hfull
    refine (claim_test (stop := stop) hp hpc2 hrsp2 (by rw [hd2]; exact hin.frM) hin.frN
      (by rw [hd2]; exact hin.stop) hCF).monoR fun st3 ⟨hd3, hreg3, hdf3, hpc3⟩ ↦
        ⟨hd3.trans hd2, (hreg3 .rsp).trans hrsp2, (hreg3 .rbx).trans hrbx2, (hreg3 .r15).trans hr152,
          (hreg3 .r14).trans (hreg2 .r14 (by simp)), (hreg3 .rdi).trans hrdi2,
          (hreg3 .r12).trans hr122, (hreg3 .r13).trans hr132, (hreg3 .rcx).trans hrcx2,
          fun r hr ↦ (hreg3 r).trans (hreg2 r (hsub hr)), hdf3.trans hdf2,
          .inr ⟨hfull, by rw [hpc3, hrdi2]⟩⟩
  · refine .done _ ⟨hd2, hrsp2, hrbx2, hr152, hreg2 .r14 (by simp), hrdi2, hr122, hr132, hrcx2,
      fun r hr ↦ hreg2 r (hsub hr), hdf2,
      .inl ⟨?_, hfull⟩⟩
    rw [← label_4_eq hp]
    refine pc_cond_true hpc2 ?_
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hcap]
    simpa [SlotFull] using hfull

end

end ProverX64V3Clmul.KeccakGkr.Skip
