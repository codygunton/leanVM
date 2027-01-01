module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverAsm.Runtime.X64.MaskedCall
public import Elf.X64.Frame
import all Elf.X64.Frame
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import ProverAsm.Heavy

/-!
# RSP and the mapped memory across one instruction, by a check of its text (x86-64)

The frame of a long function is the same at each of its own instructions, if none of them writes RSP. This module says it without a walk:

- `flatDir`: the instruction is of a kind that the pinned code has, and it does not write RSP or the direction flag, and it is no call and no return. It is a check of the text alone;
- **`step1_flat`**: a machine step from the address of such an instruction keeps RSP and the direction flag;
- **`step1_call`**: a machine step from the address of a call sets RSP 8 lower and keeps the direction flag;
- **`step1_mapped`**: each machine step keeps each byte of data memory mapped, whatever the instruction is (Kraken's stores need mapped bytes).
-/

namespace ProverX64V3Clmul.Runtime.SpKeep

open NativeRustcX64 NativeRustcX64.Sym
open Kraken.X64 (Operation)

@[expose] public section

/-- The register is no part of RSP. -/
def okReg {w : Width} (r : Reg w) : Bool := decide (r.base ≠ .rsp)

/-- The destination is no part of RSP. -/
def okDst {w : Width} : RegOrMem w → Bool
  | .reg r => okReg r
  | .mem _ => true

/-- **The operation does not write RSP or the direction flag, and it is no call and no return.** The operations that the pinned function does not have are refused. -/
def flatOp {w : Width} : Operation w → Bool
  | .mov d _ | .setcc _ d | .add d _ | .adc d _ | .sub d _ | .sbb d _ | .and d _ | .or d _ | .xor d _ => okDst d
  | .movzx d _ => okDst d
  | .inc d | .dec d | .neg d | .not d | .shl d _ | .shr d _ => okDst d
  | .cmovcc _ r _ | .lzcnt r _ | .tzcnt r _ | .bsr r _ | .popcnt r _ => okReg r
  | .lea r _ => okReg r
  | .shlx r _ _ | .shrx r _ _ | .bzhi r _ _ => okReg r
  | .andn r _ _ => okReg r
  | .mulx h l _ => okReg h && okReg l
  | .imul (some d) _ _ => okDst d
  | .imul none d _ => okDst d
  | .xchg d s => okDst d && okReg s
  | .lock .inc _ | .lock (.cmpxchg _) _ => true
  | .cmp _ _ | .test _ _ | .bt _ _ | .div _ | .jcc _ _ | .jmp _ | .nop | .pause => true
  | _ => false

/-- An AVX operation has no destination in RSP. -/
def flatAvx {w : AvxWidth} : AvxOperation w → Bool
  | .movOut _ d _ | .vmovOut _ d _ => okDst d
  | .vpextr _ d _ _ => okDst d
  | .vextractps d _ _ => okDst d
  | .movmsk _ r _ | .vmovmsk _ r _ => okReg r
  | .vcvttsd2si _ r _ => okReg r
  | _ => true

/-- **The instruction does not write RSP or the direction flag, and it is no call and no return.** -/
def flatInstr : Instr → Bool
  | .regular _ _ op => flatOp op
  | .avx _ _ op => flatAvx op

/-- The instruction is a call. -/
def isCall : Instr → Bool
  | .regular _ _ (.call _) => true
  | _ => false

/-- RSP is `b` and the direction flag is `c`. -/
def Sp (b : BitVec 64) (c : Bool) (m : MachineData) : Prop := m.regs.get64 .rsp = b ∧ m.df = c

end

section
variable {b : BitVec 64} {c : Bool}

/-- An undefined value: the rest is so for each one. -/
private theorem undef_sp {α : Type} [Kraken.NondetSupportingType α] {k₁ k₂ : α → Effects} {P Q : MachineState → Prop} (h : ∀ v, (k₁ v).All P → (k₂ v).All Q)
    (h1 : (Kraken.Effects.undefined k₁).All P) : (Kraken.Effects.undefined k₂).All Q := fun v => h v (h1 v)

private theorem get_set64 (s : Reg64s) {r : Reg64} (h : r ≠ .rsp) (v : Width.W64.type) : (s.set64 r v).get64 .rsp = s.get64 .rsp := by
  cases r <;> first | rfl | exact absurd rfl h

private theorem Sp.setReg {m : MachineData} (hm : Sp b c m) {w : Width} {r : Reg w} (hr : okReg r = true) (v : w.type) : Sp b c (m.setReg r v) := by
  have h : r.base ≠ .rsp := of_decide_eq_true hr
  refine ⟨Eq.trans ?_ hm.1, hm.2⟩
  cases r with
  | low r w => cases w <;> exact get_set64 _ h _
  | _ => exact get_set64 _ h _

private theorem load_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) (w : Width) {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (m.load addr w ret₁).All P) : (m.load addr w ret₂).All Q := by
  unfold MachineData.load at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem store_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) {w : Width} (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q) (h : (m.store addr v ret₁).All P) : (m.store addr v ret₂).All Q := by
  unfold MachineData.store at h ⊢
  refine require_write_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some _ => rw [hl] at h1; exact hret _ hm h1

private theorem loadAvx_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) (w : AvxWidth) (checkAlign : Bool) {ret₁ ret₂ : w.type → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (m.loadAvx addr w ret₁ checkAlign).All P) :
    (m.loadAvx addr w ret₂ checkAlign).All Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem storeAvx_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) {w : AvxWidth} (v : w.type) (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q) (h : (m.storeAvx addr v ret₁ checkAlign).All P) :
    (m.storeAvx addr v ret₂ checkAlign).All Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some _ => rw [hl] at h1; exact hret _ hm h1

private theorem rmw_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type) {ret₁ ret₂ : w.type → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (m.rmw addr w op ret₁).All P) : (m.rmw addr w op ret₂).All Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  refine require_write_frame addr _ (fun h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h2; exact False.elim h2
  | some i =>
    rw [hl] at h2
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none => rw [hop] at h2; exact hret _ _ hm h2
    | some v => rw [hop] at h2; exact hret _ _ hm h2

variable [Kraken.Labels] [AddressSize]

private theorem regOrMem_sp {w : Width} (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : w.type → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | reg _ => exact hret _ m hm h
  | mem _ => exact load_sp hm _ w hret h

private theorem operand_sp {w : Width} (o : Operand w) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : w.type → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | regOrMem rm => exact regOrMem_sp rm p hm hret h
  | imm _ => exact hret _ m hm h

private theorem relRegOrMem_sp (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | rel _ => exact hret _ m hm h
  | reg _ => exact hret _ m hm h
  | mem _ => exact load_sp hm _ .W64 hret h

private theorem set_sp {w : Width} {d : Dst w} (hd : okDst d = true) (v : w.type) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q) (h : (m.set d v p ret₁).All P) : (m.set d v p ret₂).All Q := by
  cases d with
  | reg _ => exact hret _ (hm.setReg hd v) h
  | mem _ => exact store_sp hm _ v hret h

private theorem avxRegOrMem_sp {w : AvxWidth} (o : AvxRegOrMem w) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : Sp b c m)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁ checkAlign).All P) : (o.interp m p ret₂ checkAlign).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact loadAvx_sp hm _ w checkAlign hret h

private theorem avxShiftCount_sp (o : AvxShiftCount) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : Nat → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (o.interp m p ret₁ checkAlign).All P) :
    (o.interp m p ret₂ checkAlign).All Q := by
  cases o with
  | regOrMem rm => exact avxRegOrMem_sp rm p checkAlign hm (fun v m₁ h1 h2 => hret (v.take 64).toNat m₁ h1 h2) h
  | imm8 _ => exact hret _ m hm h

private theorem interpLow_sp {w : AvxWidth} (n : Width) (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interpLow n m p ret₁).All P) : (o.interpLow n m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_sp hm _ n hret h

private theorem interp64_sp {w : AvxWidth} (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m) {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q) (h : (o.interp64 m p ret₁).All P) : (o.interp64 m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_sp hm _ .W64 hret h

private theorem interpLowBytes_sp {w : AvxWidth} (o : AvxRegOrMem w) (bytes : Nat) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interpLowBytes bytes m p ret₁).All P) : (o.interpLowBytes bytes m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_frame _ _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem (m.linear a p) bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

omit [Kraken.Labels] [AddressSize] in
private theorem foldr_sp {α β : Type} (l : List α) {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects} {k₁ k₂ : β → MachineData → Effects}
    {P Q : MachineState → Prop} (hk : ∀ v m₁, Sp b c m₁ → (k₁ v m₁).All P → (k₂ v m₁).All Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects}, (∀ v m₁, Sp b c m₁ → (g₁ v m₁).All P → (g₂ v m₁).All Q) →
      ∀ v m₁, Sp b c m₁ → (f₁ i g₁ v m₁).All P → (f₂ i g₂ v m₁).All Q) :
    ∀ v m₁, Sp b c m₁ → (l.foldr f₁ k₁ v m₁).All P → (l.foldr f₂ k₂ v m₁).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

omit [Kraken.Labels] [AddressSize] in
private theorem foldr_sp' {α : Type} (l : List α) {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects} {k₁ k₂ : MachineData → Effects}
    {P Q : MachineState → Prop} (hk : ∀ m₁, Sp b c m₁ → (k₁ m₁).All P → (k₂ m₁).All Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects}, (∀ m₁, Sp b c m₁ → (g₁ m₁).All P → (g₂ m₁).All Q) → ∀ m₁, Sp b c m₁ → (f₁ i g₁ m₁).All P → (f₂ i g₂ m₁).All Q) :
    ∀ m₁, Sp b c m₁ → (l.foldr f₁ k₁ m₁).All P → (l.foldr f₂ k₂ m₁).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

omit [Kraken.Labels] [AddressSize] in
private theorem loadMasked_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) (n : Width) {w : AvxWidth} (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ v m₁, Sp b c m₁ → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.loadMasked addr n mask ret₁).All P) : (m.loadMasked addr n mask ret₂).All Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_sp _ hret (fun _ _ _ hg _ _ h1 h2 => ite_All (fun h3 => load_sp h1 _ n (fun _ _ h4 h5 => hg _ _ h4 h5) h3) (fun h3 => hg _ _ h1 h3) h2) _ _ hm h

omit [Kraken.Labels] [AddressSize] in
private theorem storeMasked_sp {m : MachineData} (hm : Sp b c m) (addr : BitVec 64) (n : Width) {w : AvxWidth} (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.storeMasked addr n mask v ret₁).All P) : (m.storeMasked addr n mask v ret₂).All Q := by
  unfold MachineData.storeMasked at h ⊢
  refine foldr_sp' _ hret ?_ _ hm h
  intro _ _ _ hg _ h1 h2
  exact ite_All (fun h3 => store_sp h1 _ _ (fun _ h4 h5 => hg _ h4 h5) h3) (fun h3 => hg _ h1 h3) h2

private theorem setAvx_sp {w : AvxWidth} (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : Sp b c m)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.setAvx d v p ret₁ checkAlign).All P) : (m.setAvx d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_sp hm _ v checkAlign hret h

private theorem setAvxLegacy_sp {w : AvxWidth} (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : Sp b c m)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop} (hret : ∀ m₁, Sp b c m₁ → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).All P) : (m.setAvxLegacy d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_sp hm _ v checkAlign hret h

-- As `avxOperation_preserves_df`: a failed alternative on a 512-bit operation evaluates `2 ^ 512`.
set_option exponentiation.threshold 600 in
set_option maxRecDepth 4000 in
/-- **An AVX instruction with no destination in RSP keeps RSP and the direction flag.** -/
private theorem avx_sp {w : AvxWidth} (op : AvxOperation w) (hop : flatAvx op = true) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop} (hnext : ∀ m₁, Sp b c m₁ → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (op.interp p m next₁).All P) : (op.interp p m next₂).All Q := by
  cases op
  all_goals
    dsimp only [flatAvx] at hop
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_sp _ _ p _ hm hnext h
      | with_reducible exact setAvxLegacy_sp _ _ p _ hm hnext h
      | with_reducible exact set_sp hop _ p hm hnext h
      | with_reducible exact store_sp hm _ _ hnext h
      | with_reducible exact storeMasked_sp hm _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_sp _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine avxShiftCount_sp _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine regOrMem_sp _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLow_sp _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interp64_sp _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLowBytes_sp _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine load_sp hm _ _ ?_ h; intro _ _ hm h)
      | (with_reducible refine loadMasked_sp hm _ _ _ ?_ h; intro _ _ hm h)
    first
    | done
    | with_reducible exact hnext _ (hm.setReg hop _) h
    | exact hnext _ hm h

omit [Kraken.Labels] [AddressSize] in
private theorem udivSet_sp {w : Width} (d : w.type) (n : Nat) {s : MachineData} (hs : Sp b c s) : Sp b c (udivSet w d n s) := by
  cases w with
  | W8 => exact hs.setReg (r := .low .rax .W16) rfl _
  | _ => exact Sp.setReg (hs.setReg (r := .low .rax _) rfl _) (r := .low .rdx _) rfl _

/-- **An instruction of `flatOp` keeps RSP and the direction flag.** -/
private theorem operation_sp {w : Width} (op : Operation w) (hop : flatOp op = true) (p : Std.Rco Int64) {m : MachineData} (hm : Sp b c m)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, Sp b c m₁ → (next₁ m₁).All P → (next₂ m₁).All Q) (hjmp : ∀ a m₁, Sp b c m₁ → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : (op.interp p m next₁ jmp₁).All P) : (op.interp p m next₂ jmp₂).All Q := by
  cases op with
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact operand_sp src p hm (fun _ _ h1 => set_sp hop _ p h1 hnext) h
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp src p hm (fun _ _ h1 => set_sp hop _ p h1 hnext) h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_sp hop _ p hm hnext h
  | cmovcc cc dst src | popcnt dst src | shlx dst src _ | shrx dst src _ =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp src p hm (fun _ _ h1 => hnext _ (h1.setReg hop _)) h
  | lea dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ (hm.setReg hop _) h
  | add dst src | adc dst src | sub dst src | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact operand_sp src p hm (fun _ _ h1 => regOrMem_sp dst p h1 fun _ _ h2 => set_sp hop _ p (by exact h2) hnext) h
  | inc dst | dec dst | neg dst | not dst =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp dst p hm (fun _ _ h1 => set_sp hop _ p (by exact h1) hnext) h
  | cmp x y =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp x p hm (fun _ _ h1 => operand_sp y p h1 fun _ _ h2 => hnext _ h2) h
  | mulx hi lo src =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hop
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp src p hm (fun _ _ h3 => hnext _ ((h3.setReg h2 _).setReg h1 _)) h
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_sp src1 p hm (fun _ _ h1 => operand_sp src2 p h1 fun _ _ h2 => ?_) h
    cases dst <;> exact set_sp hop _ p h2 fun _ h3 => undef_sp fun _ => undef_sp fun _ => undef_sp fun _ => undef_sp fun _ => hnext _ h3
  | test x y =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp x p hm (fun _ _ h1 => operand_sp y p h1 fun _ _ h2 => undef_sp fun _ => hnext _ h2) h
  | and dst src | or dst src | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp dst p hm (fun _ _ h1 => operand_sp src p h1 fun _ _ h2 => undef_sp fun _ => set_sp hop _ p (by exact h2) hnext) h
  | shl dst count | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_sp dst p hm (fun _ m₁ hm h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_sp hop _ p hm hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun _ h2 => ?_) (h1 af)
      refine choice_frame (fun _ h3 => ?_) h2
      exact set_sp hop _ p (by exact hm) hnext h3
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_sp src p hm (fun d m₁ hm h1 => ?_) h
    unfold divTail at h1 ⊢
    cases hf : udivFault w d (udivN w m₁) with
    | true =>
      rw [hf] at h1
      exact h1
    | false =>
      rw [hf] at h1
      intro st
      exact hnext _ (by exact udivSet_sp d _ hm) (h1 st)
  | tzcnt dst src | lzcnt dst src | bzhi dst src _ | andn dst _ src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_sp src p hm (fun _ _ h1 => undef_sp fun _ => hnext _ (by exact h1.setReg hop _)) h
  | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_sp src p hm (fun a _ hm h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases ha : (a == 0)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact hnext _ (by exact hm.setReg hop _) h2
    · simp only [ha, ↓reduceIte] at h2 ⊢
      exact hnext _ (by exact hm) h2
  | bt x y =>
    dsimp only [Operation.interp] at h ⊢
    unfold MachineData.bitTest at h ⊢
    refine operand_sp y p hm (fun _ _ hm h1 => ?_) h
    cases x with
    | reg r => exact undef_sp (fun _ => hnext _ (by exact hm)) h1
    | mem a => exact load_sp hm _ w (fun _ _ hm => undef_sp fun _ => hnext _ (by exact hm)) h1
  | xchg dst src =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hop
    cases dst with
    | reg r =>
      dsimp only [Operation.interp] at h ⊢
      exact hnext _ ((hm.setReg h1 _).setReg h2 _) h
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      exact rmw_sp hm _ w _ (fun _ _ h3 => hnext _ (h3.setReg h2 _)) h
  | lock op a =>
    cases op with
    | inc =>
      dsimp only [Operation.interp] at h ⊢
      exact rmw_sp hm _ w _ (fun _ _ h1 => hnext _ h1) h
    | cmpxchg src =>
      dsimp only [Operation.interp] at h ⊢
      refine rmw_sp hm _ w _ (fun old _ hm h1 => ?_) h
      by_cases hc : (old == m.regs.get (.low .rax w)) = true
      · simp only [hc, ↓reduceIte] at h1 ⊢
        exact hnext _ (by exact hm) h1
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hnext _ (Sp.setReg (by exact hm) (r := .low .rax w) rfl _) h1
    | _ => cases hop
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ hm h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ hm h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_sp tgt p hm (fun _ _ h1 => hjmp _ _ h1) h
  | nop | pause => exact hnext _ hm h
  | _ => cases hop

/-- **A call sets RSP 8 lower**, keeps the direction flag and writes the 8 bytes below RSP only. -/
private theorem call_sp {w : Width} {tgt : RelRegOrMem} (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hjmp : ∀ a m₁, Sp (rspOf m - 8#64) m.df m₁ → SameOutside m.dmem m₁.dmem (InRange (rspOf m - 8#64) 8) → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : ((Operation.call (w := w) tgt).interp p m next₁ jmp₁).All P) : ((Operation.call (w := w) tgt).interp p m next₂ jmp₂).All Q := by
  have push : ∀ a : BitVec 64, (({ m with regs := m.regs.set64 .rsp (m.regs.get64 .rsp - Width.W64.bytesv) } : MachineData).store
      (m.regs.get64 .rsp - Width.W64.bytesv) (w := .W64) p.upper.toBitVec (jmp₁ (.ofBitVec a))).All P →
      (({ m with regs := m.regs.set64 .rsp (m.regs.get64 .rsp - Width.W64.bytesv) } : MachineData).store
        (m.regs.get64 .rsp - Width.W64.bytesv) (w := .W64) p.upper.toBitVec (jmp₂ (.ofBitVec a))).All Q := fun a h => by
    unfold MachineData.store at h ⊢
    refine require_write_frame _ _ (fun h1 => ?_) h
    dsimp only at h1 ⊢
    cases hl : Mem.loadInt m.dmem (m.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some _ =>
      rw [hl] at h1
      refine hjmp _ _ ⟨rfl, rfl⟩ (fun q hq => ?_) h1
      exact (get?_storeInt _ _ _ _ _ (Nat.le_refl 8)).trans (ite_eq_right hq)
  dsimp only [Operation.interp] at h ⊢
  cases tgt with
  | rel _ => exact push _ h
  | reg _ => exact push _ h
  | mem a =>
    dsimp only [RelRegOrMem.interp] at h ⊢
    unfold MachineData.load at h ⊢
    refine require_read_frame _ _ (fun h1 => ?_) h
    split at h1
    · exact push _ h1
    · exact False.elim h1

end

public section
variable [Host] {k : Nat} {i : Instr} {s : MachineState} {P : MachineState → Prop}

private theorem infix_one (hd : Host.prog[k]? = some (.instr i)) : [Kraken.Directive.instr i].IsInfixAt Host.prog k :=
  List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by simpa using hj
    exact hd

/-- A machine step from the address of an instruction runs this instruction. -/
private theorem interp_of_step1 (hd : Host.prog[k]? = some (.instr i)) {m : MachineData} (h : _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ P) :
    (Directive.interp (.instr i) m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All P := by
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (instr_size_pos hd)).symm⟩
  unfold _root_.step1 Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd (by omega))] at h
  rw [hsucc, hsize]
  simp only [Directives.interp, hsize] at h
  exact h

/-- **A machine step from the address of an instruction that does not write RSP** keeps RSP and the direction flag. -/
theorem step1_flat (hd : Host.prog[k]? = some (.instr i)) (hi : flatInstr i = true) (hpc : s.pc = Host.addrOf k) (h : _root_.step1 Host.exe s P) :
    _root_.step1 Host.exe s fun s' ↦ P s' ∧ Sp (rspOf s.data) s.data.df s'.data := by
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine step1_of_interp (infix_one hd) ?_
  have h := interp_of_step1 hd h
  have hm : Sp (rspOf m) m.df m := ⟨rfl, rfl⟩
  cases i with
  | regular a w op =>
    let : AddressSize := ⟨a⟩
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    refine operation_sp op hi _ hm ?_ ?_ h
    · exact fun _ h1 h2 ↦ ⟨h2, h1⟩
    · exact fun _ _ h1 h2 ↦ ⟨h2, h1⟩
  | avx a w op =>
    let : AddressSize := ⟨a⟩
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    refine avx_sp op hi _ hm ?_ h
    exact fun _ h1 h2 ↦ ⟨h2, h1⟩

/-- **A machine step from the address of a call** sets RSP 8 lower, keeps the direction flag and writes only the 8 bytes below RSP. -/
theorem step1_call (hd : Host.prog[k]? = some (.instr i)) (hi : isCall i = true) (hpc : s.pc = Host.addrOf k) (h : _root_.step1 Host.exe s P) :
    _root_.step1 Host.exe s fun s' ↦ P s' ∧ Sp (rspOf s.data - 8#64) s.data.df s'.data ∧ SameOutside s.data.dmem s'.data.dmem (InRange (rspOf s.data - 8#64) 8) := by
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine step1_of_interp (infix_one hd) ?_
  have h := interp_of_step1 hd h
  unfold isCall at hi
  split at hi
  · next a w tgt =>
    let : AddressSize := ⟨a⟩
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    refine call_sp _ ?_ h
    exact fun _ _ h1 h2 h3 ↦ ⟨h3, h1, h2⟩
  · cases hi

/-- **Each machine step keeps the data memory mapped.** -/
theorem step1_mapped (h : _root_.step1 Host.exe s P) : _root_.step1 Host.exe s fun s' ↦ Kept s.data.dmem s'.data.dmem := by
  obtain ⟨m, pc⟩ := s
  refine raw_frame_dmem (NativeRustc.MemFrame.init (NativeRustc.MemSub.refl m.dmem)) h fun m₁ d pc' hf _ p hp ↦ ?_
  cases h1 : m₁.dmem.get? p with
  | none => rw [(hf.dom p).1 h1] at hp; cases hp
  | some v => rw [hf.sub p v h1]; rfl

end

end ProverX64V3Clmul.Runtime.SpKeep

#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.step1_flat
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.step1_call
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.step1_mapped
