module

public import ProverX64V3Clmul.KeccakGkr.Skip.TaskExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Box
public import ProverX64V3Clmul.KeccakGkr.Skip.Reduce
public import ProverX64V3Clmul.Pool.GPowers.Head
public import ProverX64V3Clmul.Pool.FillEq.Head

/-!
# A task's head (x86-64)

Each task `t` of a claim (`prover.rs:379`) takes its segment `t / written` and its block
`t % written`, the row `g + n_blocks · segment`, and the block from `Witness::layer(round, g)`,
`round = rounds[segment]`; then clears the box's sums (`memset`, `16640` bytes).

- `task_call`: from `b44` to `Witness::layer`'s entry, the frame's words written (the totals'
  buffer, the row, the next task, the totals' length).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro pc_cond_false pc_cond_true slice)
open ProverX64V3Clmul.Pool.GPowers (divS)

public section
variable [Host] {k : Nat}

theorem label_48_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_48" = Host.addrOf (k + b47Offset) :=
  hp.label (j := b47Offset) (by decide +kernel)

theorem label_50_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_50" = Host.addrOf (k + b48Offset) :=
  hp.label (j := b48Offset) (by decide +kernel)

omit [Host] in
theorem div64_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) ∧
      umodW .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  simp only [udivW, umodW, low_W64, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

omit [Host] in
theorem div32_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b) =
        BitVec.ofNat 64 (a / b) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b) =
        BitVec.ofNat 64 (a % b) := by
  simp [udivW, umodW, UnOp.apply, toNat_low, Width.bits]
  rw [Nat.mod_eq_of_lt (show a < 4294967296 by omega), Nat.mod_eq_of_lt (show b < 4294967296 by omega)]
  exact ⟨rfl, rfl⟩

/-- What `task_call` leaves, from `m`: at `Witness::layer`'s entry with the return to `b50`, RDI
the witness `wit`, RSI the round, RDX `t % written`, R15 the box, RBX, RBP and R12 to R14 kept, the
direction flag clear; memory mapped as in `m` and kept but for the return address and the frame's
words the totals' buffer `buf` (`F + 16`), the row (`F + 472`), the next task (`F + 480`) and the
totals' length `65` (`F + 488`). -/
def TaskCallOut (k : Nat) (F wit box buf : BitVec 64) (written nb t round : Nat)
    (m : MachineData) (st' : MachineState) : Prop :=
  st'.pc = Kraken.label! layerLabel ∧ retOf st'.data = Host.addrOf (k + b50Offset) ∧
    rspOf st'.data = F - 8#64 ∧ reg st'.data .rdi = wit ∧
    reg st'.data .rsi = BitVec.ofNat 64 round ∧ reg st'.data .rdx = BitVec.ofNat 64 (t % written) ∧
    reg st'.data .r15 = box ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st'.data r = reg m r) ∧
    st'.data.df = false ∧ Kept m.dmem st'.data.dmem ∧
    SameOutside m.dmem st'.data.dmem (fun p ↦ InRange (F - 8#64) 8 p ∨
      InRange (F + 16#64) 8 p ∨ InRange (F + 472#64) 24 p) ∧
    WordAt st'.data.dmem (F + 16#64) 8 buf.toNat ∧
    WordAt st'.data.dmem (F + 472#64) 8
      (BitVec.ofNat 64 (t % written + nb * (t / written))).toNat ∧
    WordAt st'.data.dmem (F + 480#64) 8 (BitVec.ofNat 64 (t + 1)).toNat ∧
    WordAt st'.data.dmem (F + 488#64) 8 65

/-- **A task's call of `Witness::layer`** (`b44` to `b49`): from `b44`, RSP `F`, R13 the task
closure `fc` (its words `written`'s address `wp`, `n_blocks`' `nbp`, the layer `lay`), R12 the
slot (its words the box, the totals' buffer `buf`, the totals' length `65`), RDI the task `t`
below `len · written` (`len` the rounds' count, at `lay + 16`; the rounds at `lay + 8`, the
witness at `lay + 24`), the round `round` at `rounds + 8 (t / written)`: at `Witness::layer`'s entry
with the return to `b50`, RDI the witness, RSI the round, RDX `t % written`, R15 the box; the
frame's words the totals' buffer (`F + 16`), the row (`F + 472`), the next task (`F + 480`) and the
totals' length (`F + 488`), memory otherwise kept but for the return address. -/
theorem task_call (hp : Placed code k) {F fc slot wp nbp lay rnds wit box buf : BitVec 64}
    {written nb len t round : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b44Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hr13 : reg st.data .r13 = fc) (hr12 : reg st.data .r12 = slot)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 t) (ht : t < len * written) (ht64 : t < 2 ^ 64)
    (hfc0 : WordAt st.data.dmem fc 8 wp.toNat) (hfc8 : WordAt st.data.dmem (fc + 8#64) 8 nbp.toNat)
    (hfc16 : WordAt st.data.dmem (fc + 16#64) 8 lay.toNat)
    (hfcM : Mapped st.data.dmem fc 32) (hfcN : NoWrap fc 32)
    (hwr : WordAt st.data.dmem wp 8 written) (hwrN : NoWrap wp 8)
    (hnb : WordAt st.data.dmem nbp 8 nb) (hnbN : NoWrap nbp 8)
    (hl8 : WordAt st.data.dmem (lay + 8#64) 8 rnds.toNat)
    (hl16 : WordAt st.data.dmem (lay + 16#64) 8 len)
    (hl24 : WordAt st.data.dmem (lay + 24#64) 8 wit.toNat)
    (hlM : Mapped st.data.dmem lay 32) (hlN : NoWrap lay 32)
    (hrd : WordAt st.data.dmem (rnds + BitVec.ofNat 64 (8 * (t / written))) 8 round)
    (hrdN : NoWrap (rnds + BitVec.ofNat 64 (8 * (t / written))) 8)
    (hs0 : WordAt st.data.dmem slot 8 box.toNat) (hs16 : WordAt st.data.dmem (slot + 16#64) 8 buf.toNat)
    (hs24 : WordAt st.data.dmem (slot + 24#64) 8 65)
    (hslM : Mapped st.data.dmem slot 32) (hslN : NoWrap slot 32)
    (hap : ∀ p, InRange (F - 8#64) 33896 p → ¬ InRange fc 32 p ∧ ¬ InRange wp 8 p ∧
      ¬ InRange slot 32 p ∧ ¬ InRange lay 32 p ∧ ¬ InRange nbp 8 p ∧
      ¬ InRange (rnds + BitVec.ofNat 64 (8 * (t / written))) 8 p)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (TaskCallOut k F wit box buf written nb t round st.data) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  have hw64 : written < 2 ^ 64 := hwr.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  have hl64 : len < 2 ^ 64 := hl16.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  have hwpos : 0 < written := by
    rcases Nat.eq_zero_or_pos written with h | h
    · rw [h, Nat.mul_zero] at ht; omega
    · exact h
  have hseg : t / written < len := (Nat.div_lt_iff_lt_mul hwpos).2 ht
  let rd := rnds + BitVec.ofNat 64 (8 * (t / written))
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (t / written) else BitVec.ofNat 64 (t % written)
  let env : Env :=
    { Env.ofMachine st.data [(F - 8#64, 33896), (fc, 32), (wp, 8), (slot, 32), (lay, 32), (nbp, 8),
        (rd, 8)] vars (Host.addrOf (k + b49Offset + b49.length)).toBitVec with
      roRegions := [1, 2, 3, 4, 5, 6] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 from hfrN⟩, ⟨hfcM, hfcN⟩, ⟨hwr.1, hwrN⟩,
      ⟨hslM, hslN⟩, ⟨hlM, hlN⟩, ⟨hnb.1, hnbN⟩, ⟨hrd.1, hrdN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 7 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 7 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have hA : ∀ {b : BitVec 64} {n : Nat}, 0 < n → n < 2 ^ 64 →
        (∀ p, InRange (F - 8#64) 33896 p → ¬ InRange b n p) → Apart (F - 8#64) 33896 b n :=
      fun hn hn' h ↦ apart_of_not_inRange (by omega) (by decide) hn fun i hi hp ↦
        h _ hp (ProverX64V3Clmul.Runtime.inRange_add hn' hi)
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).1
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).2.1
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).2.2.1
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).2.2.2.1
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).2.2.2.2.1
    · exact hA (by decide) (by decide) fun p h ↦ (hap p h).2.2.2.2.2
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, env.regions[r]? = some (b, n) → env.base r = b :=
    fun h ↦ by simp [Env.base, h]
  have hl10 : env.load 1 0 8 = wp :=
    load_of_wordAt (b := fc) (l := 32) rfl (by rw [BitVec.add_zero]; exact hfc0)
  have hl18 : env.load 1 8 8 = nbp := load_of_wordAt (b := fc) (l := 32) rfl hfc8
  have hl116 : env.load 1 16 8 = lay := load_of_wordAt (b := fc) (l := 32) rfl hfc16
  have hl20 : env.load 2 0 8 = BitVec.ofNat 64 written :=
    load_of_word (b := wp) (l := 8) rfl (by rw [BitVec.add_zero]; exact hwr)
  have hl30 : env.load 3 0 8 = box :=
    load_of_wordAt (b := slot) (l := 32) rfl (by rw [BitVec.add_zero]; exact hs0)
  have hl316 : env.load 3 16 8 = buf := load_of_wordAt (b := slot) (l := 32) rfl hs16
  have hl324 : env.load 3 24 8 = 65#64 := load_of_word (b := slot) (l := 32) rfl hs24
  have hl48 : env.load 4 8 8 = rnds := load_of_wordAt (b := lay) (l := 32) rfl hl8
  have hl416 : env.load 4 16 8 = BitVec.ofNat 64 len := load_of_word (b := lay) (l := 32) rfl hl16
  have hl424 : env.load 4 24 8 = wit := load_of_wordAt (b := lay) (l := 32) rfl hl24
  have hl50 : env.load 5 0 8 = BitVec.ofNat 64 nb :=
    load_of_word (b := nbp) (l := 8) rfl (by rw [BitVec.add_zero]; exact hnb)
  have hl60 : env.load 6 0 8 = BitVec.ofNat 64 round :=
    load_of_word (b := rd) (l := 8) rfl (by rw [BitVec.add_zero]; exact hrd)
  have hm : Match env t44S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
      trivial trivial ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp
    · show reg st.data .r13 = fc + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hr13]
    · show reg st.data .r12 = slot + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hr12]
    · show env.load 1 0 8 = wp + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hl10]
    · show env.load 1 16 8 = lay + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hl116]
    · show env.load 1 8 8 = nbp + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hl18]
    · show roundS.eval env = rd + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
      rw [show roundS = .bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.var 0) (.lit 8)) by decide]
      show BinOp.apply .add .W64 (env.load 4 8 8)
        (BinOp.apply .mul .W64 (env.vars 0) (BitVec.ofNat 64 8)) = rd
      rw [hl48, show env.vars 0 = BitVec.ofNat 64 (t / written) from rfl,
        ProverX64V3Clmul.Pool.FillEq.mul_apply]
      simp only [BinOp.apply, low_W64, ext_W64, rd]
      rw [Nat.mul_comm]
  have hv0 : env.vars 0 = BitVec.ofNat 64 (t / written) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (t % written) := rfl
  have hrdiE : env.regs .rdi = BitVec.ofNat 64 t := hrdi
  have hwne : BitVec.ofNat 64 written ≠ 0 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64] at this
    simp at this
    omega
  -- `b44`: `written` is not zero.
  obtain ⟨hx44, -, -⟩ := t44_out
  refine exec_at_ro (b44_in_code.trans hp.1 (by decide)) t44.run hwf
    (fun _ h ↦ by rw [hx44] at h; cases h) hpc hm fun s1 hm1 hp1 ↦ ?_
  rw [hx44] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval]
    rw [test64_eq, hl20]
    exact beq_eq_false_iff_ne.mpr hwne)
  rw [Nat.add_assoc, b44_next] at hp1'
  -- `b45`: the slot's words, `t` and `written` below `2 ^ 32` or not.
  obtain ⟨hx45, h46a, h46rax, h46rdx, h46rcx, h46b, h47a, h47rax, h47rdx, h47rcx, hdiv⟩ := t45_out
  refine exec_at_ro (b45_in_code.trans hp.1 (by decide)) t45.run hwf
    (fun _ h ↦ by rw [hx45] at h; cases h) hp1' hm1 fun s2 hm2 hp2 ↦ ?_
  rw [hx45] at hp2
  have hc45 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .rdi) (.load 2 0 8))
      (.lit 32)) (.lit 0)).eval env = decide (t < 2 ^ 32 ∧ written < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval]
    rw [hrdiE, hl20]
    exact ProverX64V3Clmul.Pool.FillEq.shr_or_eq_zero ht64 hw64
  suffices key : ∀ s : MachineState, s.pc = Host.addrOf (k + b48Offset) →
      Match env t46b.out s.data →
      Eventually (step1 Host.exe) (TaskCallOut k F wit box buf written nb t round st.data) s by
    by_cases h32 : t < 2 ^ 32 ∧ written < 2 ^ 32
    · -- The 32-bit `div` (`b47`).
      have hp2' := pc_cond_true hp2 (by rw [hc45]; exact decide_eq_true h32)
      rw [label_48_eq hp] at hp2'
      have hk47 := b47_in_code.trans hp.1 (by decide)
      refine exec_at_ro (hk47.slice' 0 3 (by decide)) t47a.run hwf
        (fun _ h ↦ by rw [h47a] at h; cases h) (by rw [hp2', Nat.add_zero]) hm2 fun s3 hm3 hp3 ↦ ?_
      rw [h47a] at hp3
      simp only [PcOk, show (slice b47 0 3).length = 3 by decide] at hp3
      obtain ⟨d3, pc3⟩ := s3
      simp only at hp3 hm3
      subst hp3
      have hrax3 := hm3.regs .rax _ h47rax
      have hrcx3 := hm3.regs .rcx _ h47rcx
      have hrdx3 := hm3.regs .rdx _ h47rdx
      simp only [Sym.eval] at hrax3 hrcx3
      rw [hl20] at hrcx3
      rw [hrdiE] at hrax3
      obtain ⟨hq, hrm⟩ := div32_eq h32.1 h32.2
      refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
        (by have h := hk47.slice' 3 1 (by decide)
            rwa [show slice b47 3 1 = [divDir .W32 .rcx] by decide +kernel] at h)
        hm3 (by rw [hrdx3]; rfl) (fun h ↦ by
          rw [hrcx3] at h
          have := congrArg BitVec.toNat h
          simp [toNat_low, Width.bits] at this
          omega)
        (by rw [hv0, hrax3, hrcx3, hq]) (by rw [hv1, hrax3, hrcx3, hrm])) fun s hs ↦ ?_
      obtain ⟨hps, hms⟩ := hs
      refine key s ?_ (hdiv ▸ hms)
      rw [hps, ← b47_next]
      rfl
    · -- The 64-bit `div` (`b46`).
      have hp2' := pc_cond_false hp2 (by rw [hc45]; exact decide_eq_false h32)
      rw [Nat.add_assoc, b45_next] at hp2'
      have hk46 := b46_in_code.trans hp.1 (by decide)
      refine exec_at_ro (hk46.slice' 0 2 (by decide)) t46a.run hwf
        (fun _ h ↦ by rw [h46a] at h; cases h) (by rw [hp2', Nat.add_zero]) hm2 fun s3 hm3 hp3 ↦ ?_
      rw [h46a] at hp3
      simp only [PcOk, show (slice b46 0 2).length = 2 by decide] at hp3
      obtain ⟨d3, pc3⟩ := s3
      simp only at hp3 hm3
      subst hp3
      have hrax3 := hm3.regs .rax _ h46rax
      have hrcx3 := hm3.regs .rcx _ h46rcx
      have hrdx3 := hm3.regs .rdx _ h46rdx
      simp only [Sym.eval] at hrax3 hrcx3
      rw [hl20] at hrcx3
      rw [hrdiE] at hrax3
      obtain ⟨hq, hrm⟩ := div64_eq ht64 hw64
      refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
        (by have h := hk46.slice' 2 1 (by decide)
            rwa [show slice b46 2 1 = [divDir .W64 .rcx] by decide +kernel] at h)
        hm3 (by rw [hrdx3]; rfl) (by rw [hrcx3, low_W64]; exact hwne)
        (by rw [hv0, hrax3, hrcx3, hq]) (by rw [hv1, hrax3, hrcx3, hrm])) fun s hs ↦ ?_
      obtain ⟨hps, hms⟩ := hs
      refine exec_at_ro (hk46.slice' 3 1 (by decide)) t46b.run hwf
        (fun _ h ↦ by rw [h46b] at h; cases h) (by rw [hps]) hms fun s4 hm4 hp4 ↦ ?_
      rw [h46b] at hp4
      exact key s4 (hp4.trans (label_50_eq hp)) hm4
  intro s hpc4 hm4
  -- `b48`: the segment below the rounds' count.
  obtain hx48 := t48_out
  refine exec_at_ro (b48_in_code.trans hp.1 (by decide)) t48.run hwf
    (fun _ h ↦ by rw [hx48] at h; cases h) hpc4 hm4 fun s5 hm5 hp5 ↦ ?_
  rw [hx48] at hp5
  have hp5' := pc_cond_false hp5 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hv0, hl416, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64,
      Nat.mod_eq_of_lt (show t / written < 2 ^ 64 by omega)]
    simp [hseg])
  rw [Nat.add_assoc, b48_next] at hp5'
  -- `b49`: the row, the next task, the call.
  obtain ⟨hx49, hm49, hrdi49, hrsi49, hrdx49, hrsp49, hr1549, hr1249, hr1349, hk49⟩ := t49_out
  refine exec_at_ro (b49_in_code.trans hp.1 (by decide)) t49.run hwf (fun _ _ ↦ rfl) hp5' hm5
    fun s6 hm6 hp6 ↦ ?_
  rw [hx49] at hp6
  obtain ⟨hpc6, hret6⟩ := hp6
  have hreg : ∀ {r : Reg64} {v : Sym}, t49.out.reg r = some v → reg s6.data r = v.eval env :=
    fun h ↦ hm6.regs _ _ h
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  have hwin : ∀ {o l : Nat} {p : BitVec 64}, o + l ≤ 33896 → 0 < l →
      (InRange (F - 8#64 + BitVec.ofNat 64 o) l p ↔
        (F - 8#64).toNat + o ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + o + l) :=
    fun h hl ↦ inRange_win (by omega) hl
  have e16 : F + 16#64 = F - 8#64 + BitVec.ofNat 64 24 := by bv_omega
  have e472 : F + 472#64 = F - 8#64 + BitVec.ofNat 64 480 := by bv_omega
  have e480 : F + 480#64 = F - 8#64 + BitVec.ofNat 64 488 := by bv_omega
  have e488 : F + 488#64 = F - 8#64 + BitVec.ofNat 64 496 := by bv_omega
  have hwr0 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 33896 →
      (∀ i < 8, findWrite 0 (o + i) t49.out.mem = some (v, i)) →
      WordAt s6.data.dmem (F - 8#64 + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun ho h ↦ ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt
      (hm6.bytesAt_write (r := 0) (o := _) (n := 8) rfl ho h)
  refine .done _ ⟨hpc6, by rw [hret6, Nat.add_assoc, b49_next], ?_, ?_, ?_, ?_, ?_, ?_,
    hm6.df.trans hdf, hm6.kept_ro hwf, ?_, ?_, ?_, ?_, ?_⟩
  · show reg s6.data .rsp = _
    rw [hreg hrsp49]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  · rw [hreg hrdi49]; exact hl424
  · rw [hreg hrsi49]; exact hl60
  · rw [hreg hrdx49]; exact hv1
  · rw [hreg hr1549]; exact hl30
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hreg (hk49 .rbx (mem_allRegs _) (by decide))]; rfl
    · rw [hreg (hk49 .rbp (mem_allRegs _) (by decide))]; rfl
    · rw [hreg hr1249, hr12]
      show slot + BitVec.ofInt 64 0 = slot
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
    · rw [hreg hr1349, hr13]
      show fc + BitVec.ofInt 64 0 = fc
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
    · rw [hreg (hk49 .r14 (mem_allRegs _) (by decide))]; rfl
  · intro p hp
    refine hm6.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp ?_
    rw [hm49] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [e16, e472, hwin (by decide) (by decide), hwin (by decide) (by decide)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (a := F - 8#64) (n := 8) (by omega)]
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> simp only at h1 h2 <;> omega
  · rw [e16]
    have h := hwr0 (o := 24) (by decide) fun i hi ↦ (t49_find i hi).1
    rwa [show (Sym.load 3 16 8).eval env = buf from hl316] at h
  · rw [e472]
    have h := hwr0 (o := 480) (by decide) fun i hi ↦ (t49_find i hi).2.1
    rwa [show (Sym.bin .add .W64 (.var 1) (.bin .mul .W64 (.load 5 0 8) (.var 0))).eval env =
        BitVec.ofNat 64 (t % written + nb * (t / written)) by
      show BinOp.apply .add .W64 (env.vars 1) (BinOp.apply .mul .W64 (env.load 5 0 8) (env.vars 0)) = _
      rw [hv1, hv0, hl50, ProverX64V3Clmul.Pool.FillEq.mul_apply]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]] at h
  · rw [e480]
    have h := hwr0 (o := 488) (by decide) fun i hi ↦ (t49_find i hi).2.2.1
    rwa [show (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (t + 1) by
      show BinOp.apply .add .W64 (env.regs .rdi) (BitVec.ofNat 64 1) = _
      rw [hrdiE]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]] at h
  · rw [e488]
    have h := hwr0 (o := 496) (by decide) fun i hi ↦ (t49_find i hi).2.2.2
    rwa [show (Sym.load 3 24 8).eval env = 65#64 from hl324] at h

end

end ProverX64V3Clmul.KeccakGkr.Skip
