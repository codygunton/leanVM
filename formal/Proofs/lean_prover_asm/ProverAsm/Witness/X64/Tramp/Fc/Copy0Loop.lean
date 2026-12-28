module

public import ProverAsm.Witness.X64.Tramp.Fc.Copy0Walks
public import ProverAsm.Witness.X64.Tramp.Fc.CopyLoop

/-!
# Round `0`'s stream copy: the loop of non-temporal stores

The loop of round `0`'s copy (directives `672` to `683`, `wZL`): R15 the destination's 64-byte
aligned address `A`, RAX the source's `Sv` plus `32`, RCX the offset `c`, R14 the bound `B`; each
iteration copies the 64 bytes at `Sv + c` to `A + c` by two `vmovups`/`vmovntdq` pairs, adds 64 to
RCX and repeats while RCX is below R14.

- `ZLoopOk m A Sv B c`: the machine state at the loop's head;
- `zloop_iter`: one iteration, as `ntLoop` (`ProverAsm.Witness.X64.Tramp.Stream`) asks.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl align_bound)

section
variable [Kraken.Labels]

/-- The loop's ghosts. -/
@[expose] public def zlVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv + 32#64
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] public def zlEnv (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  zLT.env m (rlRegions A Sv c) (zlVars A Sv B c)

/-- **The loop's head**: R15, RAX, R14 and RCX; the bound a multiple of 64 past `c`; the chunks
from `c` to `B` mapped, not wrapping, apart. -/
public structure ZLoopOk (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Prop where
  r15 : m.regs.get64 .r15 = A
  rax : m.regs.get64 .rax = Sv + 32#64
  r14 : m.regs.get64 .r14 = BitVec.ofNat 64 B
  rcx : m.regs.get64 .rcx = BitVec.ofNat 64 c
  cB : c + 64 ≤ B
  Bmod : B % 64 = 0
  cmod : c % 64 = 0
  Blt : B < 2 ^ 32
  Aal : A.toNat % 64 = 0
  dst : Mapped m.dmem (A + BitVec.ofNat 64 c) (B - c)
  dstNoWrap : (A + BitVec.ofNat 64 c).toNat + (B - c) ≤ 2 ^ 64
  src : Mapped m.dmem (Sv + BitVec.ofNat 64 c) (B - c)
  srcNoWrap : (Sv + BitVec.ofNat 64 c).toNat + (B - c) ≤ 2 ^ 64
  apart : Apart (A + BitVec.ofNat 64 c) (B - c) (Sv + BitVec.ofNat 64 c) (B - c)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem zl_wf {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c) :
    (zlEnv m A Sv B c).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [rlRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ h.dst i (by have := h.cB; omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.dstNoWrap; have := h.cB; omega⟩
    · exact ⟨fun i hi ↦ h.src i (by have := h.cB; omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.srcNoWrap; have := h.cB; omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [zLT]) hro
      · simp [rlRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [rlRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      have := h.apart
      have := h.cB
      unfold Apart at *
      omega
    · simp [rlRegions] at hb'

theorem zl_match {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c) :
    Match (zlEnv m A Sv B c) zLT.S m := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := h.Aal; have := h.cmod; omega
  refine Tpl.match_of (by simp [RegionsOk, rlRegions, zLT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [zLT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [zLT] at hw)
    (fun p hp ↦ by simp [zLT] at hp)
  · simp only [zLT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.r15
    · exact h.rcx
    · exact h.rax
    · exact h.r14
  · simp only [zLT, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [zLT, zlDst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show Sv + 32#64 + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [show BitVec.ofInt 64 32 = 32#64 from rfl, BitVec.add_assoc, BitVec.add_comm 32#64,
        ← BitVec.add_assoc]

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem zl_bytes {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c)
    (hm : Match (zlEnv m A Sv B c) wZL.S0 d) {i : Nat} (hi : i < 64) :
    d.dmem.get? (A + BitVec.ofNat 64 c + BitVec.ofNat 64 i) =
      m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [wZL_bytes i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (zlEnv m A Sv B c) =
    (zlEnv m A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap := h.src i (by have := h.cB; omega)
  show some (((m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem zl_same {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c)
    (hm : Match (zlEnv m A Sv B c) wZL.S0 d) :
    SameOutside m.dmem d.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (zl_wf h) wZL_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := h.dstNoWrap
  have := h.cB
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but RCX and RDX.** -/
theorem zl_regs {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c)
    (hm : Match (zlEnv m A Sv B c) wZL.S0 d) {r : Reg64} (h1 : r ≠ .rcx) (h2 : r ≠ .rdx) :
    d.regs.get64 r = m.regs.get64 r := by
  have hr := (wZL_regs.2 r (mem_allRegs r) h1 h2)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (zLT_some r (mem_allRegs r))
  exact (zl_match h).reg_eq hm hv (hr.trans hv)

/-- **The next iteration's head.** -/
theorem zl_next {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c)
    (hm : Match (zlEnv m A Sv B c) wZL.S0 d) (hcB : c + 128 ≤ B) : ZLoopOk d A Sv B (c + 64) where
  r15 := (zl_regs h hm (by decide) (by decide)).trans h.r15
  rax := (zl_regs h hm (by decide) (by decide)).trans h.rax
  r14 := (zl_regs h hm (by decide) (by decide)).trans h.r14
  rcx := by
    rw [hm.regs .rcx _ wZL_regs.1]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  cB := hcB
  Bmod := h.Bmod
  cmod := by have := h.cmod; omega
  Blt := h.Blt
  Aal := h.Aal
  dst i hi := by
    rw [addr_more]
    exact hm.kept_ro (zl_wf h) _ (h.dst (64 + i) (by omega))
  dstNoWrap := by
    have := h.dstNoWrap
    rw [toNat_shift (by omega)]
    omega
  src i hi := by
    rw [addr_more]
    exact hm.kept_ro (zl_wf h) _ (h.src (64 + i) (by omega))
  srcNoWrap := by
    have := h.srcNoWrap
    rw [toNat_shift (by omega)]
    omega
  apart := by
    have := h.apart
    have h1 := h.dstNoWrap
    have h2 := h.srcNoWrap
    unfold Apart at *
    rw [toNat_shift (by omega), toNat_shift (by omega)]
    omega

/-- The loop's condition at offset `c`: back to the head while `c + 64 < B`. -/
theorem zl_cond {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : ZLoopOk m A Sv B c) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)).eval (zlEnv m A Sv B c) =
      decide (c + 64 < B) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, zlEnv, Tpl.env, Env.ofMachine, zlVars,
    low_W64, ext_W64]
  simp only [show (71 = 70) = False by decide, show (61 = 70) = False by decide,
    show (61 = 71) = False by decide, show (61 = 72) = False by decide, ite_false, ite_true]
  have := h.Blt; have := h.cB
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 64 + c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
    Nat.add_comm]

end

section
variable [Host] {k : Nat}

/-- **One iteration of the loop**, as `ntLoop` asks: the 64 bytes at `Sv + c` copied to `A + c`,
memory written only there, the registers but RCX and RDX and the direction flag kept, back to the
head while `c + 64 < B`. -/
public theorem zloop_iter {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {A Sv : BitVec 64} {B : Nat} (hB : B ≤ 2 ^ 64)
    (hd : ∀ q, InRange A B q → Rd q ∧ Wr q) (hs : ∀ q, InRange Sv B q → Rd q) (c : Nat)
    (m : MachineData) (h : ZLoopOk m A Sv B c) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦
      Copied m.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept m.dmem st.data.dmem ∧
      ((∀ r, r ≠ .rcx → r ≠ .rdx → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df) ∧
      (c + 64 < B → st.pc = Host.addrOf (k + zlAt) ∧ ZLoopOk st.data A Sv B (c + 64)) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + zlOut))) ⟨m, Host.addrOf (k + zlAt)⟩ := by
  obtain ⟨cd, hw, hcd⟩ := wZL_leaves
  subst hcd
  have hwf := zl_wf h
  have hc := zl_cond h
  have hcB := h.cB
  refine ProverAsm.Runtime.walk_thenIn hp hw hwf (.of ⟨ProverAsm.Runtime.rwIn fun i hi ↦ hd _ (inRange_sub hcB hB hi),
    ProverAsm.Runtime.roIn (show 1 ∈ [1] by decide) fun i hi ↦ hs _ (inRange_sub hcB hB hi), trivial⟩) ⟨trivial, trivial, trivial⟩ rfl (zl_match h)
    ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, ⟨hcs, -⟩, hpc⟩ := hl
    simp only at hcs
    rw [hc] at hcs
    refine .done _ ⟨fun i hi ↦ zl_bytes h hm hi, zl_same h hm, hm.kept_ro hwf,
      ⟨fun r h1 h2 ↦ zl_regs h hm h1 h2, hm.df⟩, fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · exact ⟨hpc, zl_next h hm (by have := h.Bmod; have := h.cmod; omega)⟩
  · simp at hcs; omega
  · simp at hcs; omega
  · exact hpc

end

end ProverAsm.Witness.X64.Tramp.Fc
