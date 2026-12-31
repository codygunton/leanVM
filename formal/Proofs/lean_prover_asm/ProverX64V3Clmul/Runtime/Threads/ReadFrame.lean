module

public import Elf.X64.Sym.Access
public import Elf.MemMono
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# The read frame of a confined step

`step1Acc_agree`: a step whose memory accesses are within `Rd` and `Wr` (`Sym.step1Acc`, the runtime contracts'
`step1In`) does the same from every memory that agrees with its own on the bytes of `Rd` and `Wr`. So another thread
that writes only outside a step's footprint cannot change what the step does. The proof is `Elf.X64.Frame`'s
two-memory simulation (`step1_frame_dmem`), with Kraken's `All` replaced by the checked `AllAcc` and the frame
`MemFrame` by agreement on `Rd` and `Wr` (`Ag`): each load and store asks for its span, which the check puts within
`Rd` or `Wr`, where the two memories agree.
-/

namespace NativeRustcX64

open NativeRustc

public section

/-- The memories `d₁` and `d₂` agree on the bytes of `Rd` and `Wr`. -/
def Ag (Rd Wr : BitVec 64 → Prop) (d₁ d₂ : DataMem) : Prop :=
  ∀ q, Rd q ∨ Wr q → d₁.get? q = d₂.get? q

section
variable {Rd Wr : BitVec 64 → Prop}

theorem loadInt_ag {d₁ d₂ : DataMem} (hf : Ag Rd Wr d₁ d₂) {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, Rd (a + BitVec.ofNat 64 i) ∨ Wr (a + BitVec.ofNat 64 i)) :
    Mem.loadInt d₂ a n = Mem.loadInt d₁ a n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  exact (hf _ (h i (List.mem_range.mp hi))).symm

/-- The low bytes an AVX extension reads fit in a span. -/
theorem lowBytes_lt (w : AvxWidth) (a b : Width) : w.bits / a.bits * b.bytes < 2 ^ 64 := by
  have h2 : w.bits ≤ 512 := by cases w <;> decide
  have h3 : b.bytes ≤ 8 := by cases b <;> decide
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (Nat.div_le_self _ _) h2) h3) (by decide)

theorem storeInt_ag {d₁ d₂ : DataMem} (hf : Ag Rd Wr d₁ d₂) (a : BitVec 64) (n : Nat) (v : Int) :
    Ag Rd Wr (Mem.storeInt d₁ a n v) (Mem.storeInt d₂ a n v) := by
  intro q hq
  unfold Mem.storeInt
  rw [get?_storeBytes, get?_storeBytes, hf q hq]


/-- A branch on a `Bool` is framed by framing both arms. -/
private theorem ite_All {c : Bool} {a₁ b₁ a₂ b₂ : Effects} {P Q : MachineState → Prop}
    (ha : a₁.AllAcc Rd Wr P → a₂.AllAcc Rd Wr Q) (hb : b₁.AllAcc Rd Wr P → b₂.AllAcc Rd Wr Q)
    (h : (if c = true then a₁ else b₁).AllAcc Rd Wr P) : (if c = true then a₂ else b₂).AllAcc Rd Wr Q := by
  cases c
  · exact hb h
  · exact ha h

/-! ### Division

`div` and `idiv` are restated here once, as a test for the divide error and the state they write, each read off the
registers, and the restatement is proved equal to the semantics by `rfl`. The frame proofs then reason about the
restatement for every width at once. Unfolding the semantics instead, as the other cases do, copies the quotient into
every field of the machine state, and elaborating that ran past 10 GB. -/

/-- A division's tail: a divide error, or the state `s` with any flags. -/
private def divTail (fault : Bool) (s : MachineData) (next : MachineData → Effects) : Effects :=
  if fault then .divide_error else .undefined fun status : StatusFlags => next { s with status }

/-- `div`'s dividend: `ax`, or `rdx:rax` at the width. -/
private def udivN (w : Width) (s : MachineData) : Nat :=
  match (generalizing := false) w with
  | .W8 => (s.regs.get (.low .rax .W16)).toNat
  | _ => (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- `div` faults on a zero divisor or a quotient that does not fit. -/
private def udivFault (w : Width) (b : w.type) (n : Nat) : Bool :=
  b == 0 || (BitVec.ofNat w.bits (n / b.toNat)).toNat != n / b.toNat

/-- `div`'s quotient and remainder, written to `al`/`ah` or `rax`/`rdx`. -/
private def udivSet (w : Width) (b : w.type) (n : Nat) (s : MachineData) : MachineData :=
  let q := n / b.toNat
  let r := n % b.toNat
  match (generalizing := false) w with
  | .W8 => s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
  | _ => (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)

/-- `idiv`'s dividend: `ax`, or `rdx:rax` at the width, signed. -/
private def sdivN (w : Width) (s : MachineData) : Int :=
  match (generalizing := false) w with
  | .W8 => (s.regs.get (.low .rax .W16)).toInt
  | _ => (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- `idiv` faults on a zero divisor or a quotient that does not fit. -/
private def sdivFault (w : Width) (b : w.type) (n : Int) : Bool :=
  b == 0 || (BitVec.ofInt w.bits (n.tdiv b.toInt)).toInt != n.tdiv b.toInt

/-- `idiv`'s quotient and remainder, written to `al`/`ah` or `rax`/`rdx`. -/
private def sdivSet (w : Width) (b : w.type) (n : Int) (s : MachineData) : MachineData :=
  let q := n.tdiv b.toInt
  let r := n.tmod b.toInt
  match (generalizing := false) w with
  | .W8 => s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
  | _ => (s.setReg (.low .rax w) (.ofInt _ q)).setReg (.low .rdx w) (.ofInt _ r)

private theorem interp_div [Kraken.Labels] [AddressSize] {w : Width} (src : RegOrMem w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    (Operation.div src).interp p s next jmp =
      src.interp s p (fun b s => divTail (udivFault w b (udivN w s)) (udivSet w b (udivN w s) s) next) :=
  rfl

private theorem interp_idiv [Kraken.Labels] [AddressSize] {w : Width} (src : RegOrMem w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    (Operation.idiv src).interp p s next jmp =
      src.interp s p (fun b s => divTail (sdivFault w b (sdivN w s)) (sdivSet w b (sdivN w s) s) next) :=
  rfl

private theorem udivN_dmem (w : Width) (s : MachineData) (d : DataMem) :
    udivN w { s with dmem := d } = udivN w s := by
  cases w <;> rfl

private theorem sdivN_dmem (w : Width) (s : MachineData) (d : DataMem) :
    sdivN w { s with dmem := d } = sdivN w s := by
  cases w <;> rfl

private theorem udivSet_dmem (w : Width) (b : w.type) (n : Nat) (s : MachineData) (d : DataMem) :
    udivSet w b n { s with dmem := d } = { udivSet w b n s with dmem := d } := by
  cases w <;> rfl

private theorem sdivSet_dmem (w : Width) (b : w.type) (n : Int) (s : MachineData) (d : DataMem) :
    sdivSet w b n { s with dmem := d } = { sdivSet w b n s with dmem := d } := by
  cases w <;> rfl

private theorem udivSet_dmem_eq (w : Width) (b : w.type) (n : Nat) (s : MachineData) :
    (udivSet w b n s).dmem = s.dmem := by
  cases w <;> rfl

private theorem sdivSet_dmem_eq (w : Width) (b : w.type) (n : Int) (s : MachineData) :
    (sdivSet w b n s).dmem = s.dmem := by
  cases w <;> rfl

private theorem udivSet_zmms_df (w : Width) (b : w.type) (n : Nat) (s : MachineData) :
    (udivSet w b n s).zmms = s.zmms ∧ (udivSet w b n s).df = s.df := by
  cases w <;> exact ⟨rfl, rfl⟩

private theorem sdivSet_zmms_df (w : Width) (b : w.type) (n : Int) (s : MachineData) :
    (sdivSet w b n s).zmms = s.zmms ∧ (sdivSet w b n s).df = s.df := by
  cases w <;> exact ⟨rfl, rfl⟩

/-- A division's tail frames when its states differ only in their data memory, which frames. -/
private theorem divTail_frame {fault : Bool} {s : MachineData} {d₂ : DataMem}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hf : Ag Rd Wr s.dmem d₂)
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (divTail fault s next₁).AllAcc Rd Wr P) : (divTail fault { s with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext { s with status := st } d₂ hf (h st)
  · exact h

/-- A division's tail keeps `zmms` and `df` when its state does. -/
private theorem divTail_preserves {m s : MachineData} {fault : Bool}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hs : s.zmms = m.zmms ∧ s.df = m.df)
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (divTail fault s next₁).AllAcc Rd Wr P) : (divTail fault s next₂).AllAcc Rd Wr Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext _ hs.1 hs.2 (h st)
  · exact h

/-- **A read's request puts its bytes within `Rd`.** -/
private theorem require_read_ag (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (∀ i < n, Rd (addr + BitVec.ofNat 64 i)) → (ok₁ ()).AllAcc Rd Wr P → (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_read_access addr (UInt64.ofNat n) ok₁).AllAcc Rd Wr P) :
    (Kraken.require_access require_read_access addr (UInt64.ofNat n) ok₂).AllAcc Rd Wr Q := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  have ha := addr.isLt
  have hat : ∀ i, i < n → (addr + BitVec.ofNat 64 i).toNat = (addr.toNat + i) % 2 ^ 64 := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn)]
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, hok (fun i hi => ?_) h.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    rw [Nat.mod_eq_of_lt (by omega)] at e
    refine h.1 _ ?_ ?_ <;> simp only [Fin.val_castSucc, BitVec.val_toFin, hb, e] <;> omega
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, h.2.1, hok (fun i hi => ?_) h.2.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    by_cases hw : addr.toNat + i < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at e
      refine h.1 _ ?_ ?_
      · simp only [Fin.val_castSucc, BitVec.val_toFin, e]; omega
      · simp only [Fin.val_last, UInt64.size, e]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      refine h.2.1 _ (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size, hb, e]
      omega

/-- **A write's request puts its bytes within `Wr`.** -/
private theorem require_write_ag (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (∀ i < n, Wr (addr + BitVec.ofNat 64 i)) → (ok₁ ()).AllAcc Rd Wr P → (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₁).AllAcc Rd Wr P) :
    (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₂).AllAcc Rd Wr Q := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  have ha := addr.isLt
  have hat : ∀ i, i < n → (addr + BitVec.ofNat 64 i).toNat = (addr.toNat + i) % 2 ^ 64 := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn)]
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, hok (fun i hi => ?_) h.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    rw [Nat.mod_eq_of_lt (by omega)] at e
    refine h.1 _ ?_ ?_ <;> simp only [Fin.val_castSucc, BitVec.val_toFin, hb, e] <;> omega
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, h.2.1, hok (fun i hi => ?_) h.2.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    by_cases hw : addr.toNat + i < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at e
      refine h.1 _ ?_ ?_
      · simp only [Fin.val_castSucc, BitVec.val_toFin, e]; omega
      · simp only [Fin.val_last, UInt64.size, e]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      refine h.2.1 _ (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size, hb, e]
      omega

private theorem load_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.load addr w ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).load addr w ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.load at h ⊢
  refine require_read_ag addr w.bytes (by cases w <;> decide) (fun hr h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v =>
    rw [hl] at h1
    rw [loadInt_ag hf (fun i hi => .inl (hr i hi)), hl]
    exact hret _ m d₂ hf h1

private theorem loadAvx_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) (w : AvxWidth) (checkAlign : Bool)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.loadAvx addr w ret₁ checkAlign).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).loadAvx addr w ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_ag addr w.bytes (by cases w <;> decide) (fun hr h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v =>
      rw [hl] at h1
      rw [loadInt_ag hf (fun i hi => .inl (hr i hi)), hl]
      exact hret _ m d₂ hf h1

private theorem store_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) {w : Width} (v : w.type)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.store addr v ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).store addr v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.store at h ⊢
  refine require_write_ag addr w.bytes (by cases w <;> decide) (fun hw h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v₀ =>
    rw [hl] at h1
    rw [loadInt_ag hf (fun i hi => .inr (hw i hi)), hl]
    exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
      (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ag hf addr w.bytes v.toInt) h1

private theorem storeAvx_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) {w : AvxWidth} (v : w.type)
    (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.storeAvx addr v ret₁ checkAlign).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).storeAvx addr v ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_ag addr w.bytes (by cases w <;> decide) (fun hw h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v₀ =>
      rw [hl] at h1
      rw [loadInt_ag hf (fun i hi => .inr (hw i hi)), hl]
      exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
        (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ag hf addr w.bytes v.toInt) h1

private theorem regOrMem_frame [Kraken.Labels] [AddressSize] {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ w hret h

private theorem avxRegOrMem_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁ checkAlign).AllAcc Rd Wr P) :
    (o.interp { m with dmem := d₂ } p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact loadAvx_frame hf _ w checkAlign hret h

private theorem operand_frame [Kraken.Labels] [AddressSize] {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | regOrMem rm => exact regOrMem_frame rm p hf hret h
  | imm v => exact hret _ m d₂ hf h

private theorem avxShiftCount_frame [Kraken.Labels] [AddressSize]
    (c : AvxShiftCount) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : Nat → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (c.interp m p ret₁ checkAlign).AllAcc Rd Wr P) :
    (c.interp { m with dmem := d₂ } p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases c with
  | regOrMem rm =>
    exact avxRegOrMem_frame rm p checkAlign hf
      (fun v m₁ d₂' hf1 h1 => hret (v.take 64).toNat m₁ d₂' hf1 h1) h
  | imm8 _ => exact hret _ m d₂ hf h

private theorem relRegOrMem_frame [Kraken.Labels] [AddressSize]
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) :
    (o.interp { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | rel c => exact hret _ m d₂ hf h
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ .W64 hret h

private theorem rmw_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.rmw addr w op ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).rmw addr w op ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_ag addr w.bytes (by cases w <;> decide) (fun hr h1 => ?_) h
  refine require_write_ag addr w.bytes (by cases w <;> decide) (fun hw h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h2
    exact False.elim h2
  | some i =>
    rw [hl] at h2
    rw [loadInt_ag hf (fun i hi => .inl (hr i hi)), hl]
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none =>
      rw [hop] at h2
      exact hret _ m d₂ hf h2
    | some v =>
      rw [hop] at h2
      exact hret _ { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
        (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_ag hf addr w.bytes v.toInt) h2

private theorem set_frame [Kraken.Labels] [AddressSize] {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.set d v p ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).set d v p ret₂).AllAcc Rd Wr Q := by
  cases d with
  | reg r =>
    dsimp only [MachineData.set, MachineData.setReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact store_frame hf _ v hret h

private theorem set_status_frame [Kraken.Labels] [AddressSize] {w : Width}
    (d : Dst w) (v : w.type) (st : StatusFlags) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : ({ m with status := st }.set d v p ret₁).AllAcc Rd Wr P) :
    (({ { m with dmem := d₂ } with status := st }).set d v p ret₂).AllAcc Rd Wr Q :=
  set_frame (m := { m with status := st }) d v p hf hret h

private theorem setAvx_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.setAvx d v p ret₁ checkAlign).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).setAvx d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_frame hf _ v checkAlign hret h

private theorem setAvxLegacy_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).setAvxLegacy d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_frame hf _ v checkAlign hret h

private theorem foldl_stepString_dmem [AddressSize] (rs : List Reg64) (m : MachineData)
    (d₂ : DataMem) :
    rs.foldl (fun s r => s.stepString r 0) { m with dmem := d₂ } =
      { rs.foldl (fun s r => s.stepString r 0) m with dmem := d₂ } ∧
    (rs.foldl (fun s r => s.stepString r 0) m).dmem = m.dmem := by
  induction rs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    simpa [List.foldl, MachineData.stepString] using ih (m.stepString r 0)

private theorem repeatString_frame [AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      Ag Rd Wr m₁.dmem d₂' →
      (∀ m₂ d₂'', Ag Rd Wr m₂.dmem d₂'' →
        (k₁ m₂).AllAcc Rd Wr P → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd Wr P → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q)
    (count : Nat) {m : MachineData} {d₂ : DataMem} (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (MachineData.repeatString step count m next₁).AllAcc Rd Wr P) :
    (MachineData.repeatString step count { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  induction count generalizing m d₂ with
  | zero => exact hnext m d₂ hf h
  | succ c ih =>
    unfold MachineData.repeatString at h ⊢
    exact hstep m d₂ hf (fun m₁ d₂' hf' h' =>
      ih (m := m₁.stepString .rcx (-1)) (d₂ := d₂') hf' h') h

private theorem repString_frame [address_size : AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      Ag Rd Wr m₁.dmem d₂' →
      (∀ m₂ d₂'', Ag Rd Wr m₂.dmem d₂'' →
        (k₁ m₂).AllAcc Rd Wr P → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd Wr P → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q)
    (rs : List Reg64) {m : MachineData} {d₂ : DataMem} (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (MachineData.repString step rs m next₁).AllAcc Rd Wr P) :
    (MachineData.repString step rs { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  unfold MachineData.repString at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((m.regs.get (.low .rcx address_size.address_size)).toNat == 0 &&
      address_size.address_size == .W32) = true
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro clear
    have hcl := h clear
    cases clear with
    | false => exact hnext m d₂ hf hcl
    | true =>
      obtain ⟨heq, hdmem⟩ := foldl_stepString_dmem (Reg64.rcx :: rs) m d₂
      simp only [↓reduceIte] at hcl ⊢
      rw [heq]
      refine hnext _ d₂ ?_ hcl
      rwa [hdmem]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_frame step hstep _ hf hnext h

private theorem bitTest_frame [Kraken.Labels] [AddressSize] {w : Width}
    (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.bitTest dst src p update next₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).bitTest dst src p update next₂).AllAcc Rd Wr Q := by
  unfold MachineData.bitTest at h ⊢
  refine operand_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
  dsimp only at h1 ⊢
  cases dst with
  | reg r =>
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
    | some f =>
      dsimp only [Kraken.Effects.AllAcc, MachineData.setReg] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
  | mem a =>
    refine load_frame hf1 _ w (fun v m₂ d₂'' hf2 h2 => ?_) h1
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h2 ⊢
      intro st
      refine hnext _ d₂'' ?_ (h2 st); exact hf2
    | some f =>
      refine store_frame hf2 _ _ (fun m₃ d₃ hf3 h3 => ?_) h2
      dsimp only [Kraken.Effects.AllAcc] at h3 ⊢
      intro st
      refine hnext _ d₃ ?_ (h3 st); exact hf3

private theorem shiftCount_dmem [Kraken.Labels] (c : ShiftCountExpr) (m : MachineData) (d₂ : DataMem)
    (p : Std.Rco Int64) (w : Width) :
    c.interpMasked { m with dmem := d₂ } p w = c.interpMasked m p w := by
  unfold ShiftCountExpr.interpMasked ShiftCountExpr.interp
  cases c <;> rfl

private theorem choice_frame {c : Prop} [Decidable c] {α : Type} [Kraken.NondetSupportingType α]
    {v : α} {k₁ k₂ : α → Effects} {P Q : MachineState → Prop}
    (hk : ∀ x, (k₁ x).AllAcc Rd Wr P → (k₂ x).AllAcc Rd Wr Q)
    (h : (if c then k₁ v else undefined k₁).AllAcc Rd Wr P) :
    (if c then k₂ v else undefined k₂).AllAcc Rd Wr Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hk v h
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro x
    exact hk x (h x)

private theorem operation_interp_frame [Kraken.Labels] [AddressSize] {w : Width}
    (op : Operation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (jmp₁ a m₁).AllAcc Rd Wr P → (jmp₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁ jmp₁).AllAcc Rd Wr P) :
    (op.interp p { m with dmem := d₂ } next₂ jmp₂).AllAcc Rd Wr Q := by
  cases op with
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst v p hf1 hnext h1
  | movsx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | push src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact store_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - w.bytesv) })
      hf1 _ v hnext h1
  | pop dst =>
    dsimp only [Operation.interp] at h ⊢
    refine load_frame hf _ w (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m.regs.get64 .rsp + w.bytesv) })
      dst v p hf1 hnext h1
  | movs rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.load (s.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi delta).stepString .rdi delta)))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        Ag Rd Wr m₁.dmem d₂' →
        (∀ m₂ d₂'', Ag Rd Wr m₂.dmem d₂'' →
          (k₁ m₂).AllAcc Rd Wr P' → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd Wr P' → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine load_frame hf1 _ w (fun v _ _ hf2 h2 => ?_) h1
      refine store_frame hf2 _ v (fun _ d₂''' hf3 h3 => ?_) h2
      refine hk _ d₂''' ?_ h3
      exact hf3
    cases rep with
    | true => exact repString_frame step hstep [.rsi, .rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | stos rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi delta))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        Ag Rd Wr m₁.dmem d₂' →
        (∀ m₂ d₂'', Ag Rd Wr m₂.dmem d₂'' →
          (k₁ m₂).AllAcc Rd Wr P' → (k₂ { m₂ with dmem := d₂'' }).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd Wr P' → (step { m₁ with dmem := d₂' } k₂).AllAcc Rd Wr Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine store_frame hf1 _ _ (fun _ d₂'' hf2 h2 => ?_) h1
      refine hk _ d₂'' ?_ h2
      exact hf2
    cases rep with
    | true => exact repString_frame step hstep [.rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_frame dst _ p hf hnext h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | lea dst src =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | add dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | adc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | adcx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | adox dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | inc dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | dec dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | neg dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | sub dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_frame b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    refine hnext _ d₂'' ?_ h2
    exact hf2
  | mul src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | mulx r_hi r_lo src1 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src1 p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | imul1 src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src1 p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src2 p hf1 (fun b _ _ hf2 h2 => ?_) h1
    refine set_frame _ _ p hf2 (fun _ d₂''' hf3 h3 => ?_) h2
    intro sf zf af pf
    refine hnext _ d₂''' ?_ (h3 sf zf af pf)
    exact hf3
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_frame b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    intro af
    refine hnext _ d₂'' ?_ (h2 af)
    exact hf2
  | and dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | or dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | not dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | shl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun cf h2 => ?_) (h1 af)
      refine choice_frame (fun of h3 => ?_) h2
      exact set_status_frame dst _ _ p hf1 hnext h3
  | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun cf h2 => ?_) (h1 af)
      refine choice_frame (fun of h3 => ?_) h2
      exact set_status_frame dst _ _ p hf1 hnext h3
  | sar dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun of h2 => ?_) (h1 af)
      exact set_status_frame dst _ _ p hf1 hnext h2
  | shrd dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro af
        refine choice_frame (fun of h3 => ?_) (h1 af)
        exact set_status_frame dst _ _ p hf1 hnext h3
  | shld dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro af
        refine choice_frame (fun of h3 => ?_) (h1 af)
        exact set_status_frame dst _ _ p hf1 hnext h3
  | rol dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | ror dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | rcr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | rcl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | bswap dst =>
    cases w with
    | W32 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W64 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W8 =>
      dsimp only [Operation.interp, Kraken.Effects.AllAcc, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
    | W16 =>
      dsimp only [Operation.interp, Kraken.Effects.AllAcc, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
  | bt a b =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame a b p _ hf hnext h
  | bts dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | btr dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | btc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [udivN_dmem, udivSet_dmem]
    exact divTail_frame (by rw [udivSet_dmem_eq]; exact hf1) hnext h1
  | idiv src =>
    rw [interp_idiv] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [sdivN_dmem, sdivSet_dmem]
    exact divTail_frame (by rw [sdivSet_dmem_eq]; exact hf1) hnext h1
  | tzcnt dst src | lzcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | bsf dst src | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases hz : (a == 0) <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂' ?_ h2
      exact hf1
  | popcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | xchg dst src =>
    cases dst with
    | reg r =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h; exact hf
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      refine rmw_frame hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h
      dsimp only [MachineData.setReg] at h1 ⊢
      refine hnext _ d₂' ?_ h1; exact hf1
  | xadd dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    refine set_status_frame dst _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
    by_cases hc : (dst == .reg src) = true
    · simp only [hc, ↓reduceIte] at h2 ⊢
      exact hnext _ d₂'' hf2 h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂'' ?_ h2; exact hf2
  | cmpxchg dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    by_cases hc : (a == m.regs.get (.low .rax w)) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_status_frame dst _ _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases dst with
      | reg r =>
        dsimp only [MachineData.setReg] at h1 ⊢
        refine hnext _ d₂' ?_ h1; exact hf1
      | mem _ =>
        refine set_status_frame _ _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
        dsimp only [MachineData.setReg] at h2 ⊢
        refine hnext _ d₂'' ?_ h2; exact hf2
  | rorx dst src imm | shlx dst src imm | shrx dst src imm | sarx dst src imm =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | jrcxz l =>
    dsimp only [Operation.interp] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact hjmp _ _ _ hf h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hnext _ _ hf h
  | loop cond l =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    rcases cond with _ | (_ | _) <;> dsimp only at h ⊢ <;>
    · refine ite_All (fun h' => ?_) (fun h' => ?_) h
      · refine hjmp _ _ d₂ ?_ h'; exact hf
      · refine hnext _ d₂ ?_ h'; exact hf
  | prefetch _ _ => exact hnext _ _ hf h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_frame tgt p hf (fun _ _ _ hf1 h1 => hjmp _ _ _ hf1 h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_frame tgt p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact store_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - Width.W64.bytesv) })
      hf1 _ _ (fun _ _ hf2 h2 => hjmp _ _ _ hf2 h2) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    refine load_frame hf _ .W64 (fun ra _ d₂' hf1 h1 => ?_) h
    refine hjmp _ _ d₂' ?_ h1
    exact hf1
  | cld =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | std =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | nop => exact hnext _ _ hf h
  | pause | fence _ => exact hnext _ _ hf h
  | ud2 => simp only [Operation.interp, Kraken.Effects.AllAcc] at h
  | cbw =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h; exact hf
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_frame hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h <;>
    dsimp only [MachineData.setReg] at h1 ⊢
    all_goals first
      | (refine hnext _ d₂' ?_ h1; exact hf1)
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1)
  | bzhi dst src _ | blsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | andn dst _ src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src2 p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | pdep dst _ mask | pext dst _ mask =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame mask p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1

/-- Reading the low `n` bits of an AVX operand (`AvxRegOrMem.interpLow`) frames. -/
private theorem interpLow_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (n : Width) (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interpLow n m p ret₁).AllAcc Rd Wr P) :
    (o.interpLow n { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ n hret h

/-- Reading the low 64 bits of an AVX operand (`AvxRegOrMem.interp64`) frames. -/
private theorem interp64_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interp64 m p ret₁).AllAcc Rd Wr P) :
    (o.interp64 { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ .W64 hret h

/-- Reading the low `bytes` bytes of an AVX operand (`AvxRegOrMem.interpLowBytes`) frames. -/
private theorem interpLowBytes_frame [Kraken.Labels] [AddressSize]
    {w : AvxWidth} (o : AvxRegOrMem w) (bytes : Nat) (p : Std.Rco Int64) (hbytes : bytes < 2 ^ 64)
    {m : MachineData} {d₂ : DataMem} (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (o.interpLowBytes bytes m p ret₁).AllAcc Rd Wr P) :
    (o.interpLowBytes bytes { m with dmem := d₂ } p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_ag _ bytes hbytes (fun hr h1 => ?_) h
    cases hl : Mem.loadInt m.dmem ((a.interp m.regs p).zeroExtend 64) bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v =>
      rw [hl] at h1
      rw [loadInt_ag hf (fun i hi => .inl (hr i hi)), hl]
      exact hret _ m d₂ hf h1

/-- A right fold of framed steps over a list frames (`MachineData.loadMasked`). -/
private theorem foldr_frame {α β : Type} (l : List α)
    {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects}
    {k₁ k₂ : β → MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (k₁ v m₁).AllAcc Rd Wr P → (k₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects},
      (∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
        (g₁ v m₁).AllAcc Rd Wr P → (g₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) →
      ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
        (f₁ i g₁ v m₁).AllAcc Rd Wr P → (f₂ i g₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) :
    ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (l.foldr f₁ k₁ v m₁).AllAcc Rd Wr P → (l.foldr f₂ k₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

/-- A right fold of framed steps over a list frames (`MachineData.storeMasked`). -/
private theorem foldr_frame' {α : Type} (l : List α)
    {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects}
    {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (k₁ m₁).AllAcc Rd Wr P → (k₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects},
      (∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
        (g₁ m₁).AllAcc Rd Wr P → (g₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) →
      ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
        (f₁ i g₁ m₁).AllAcc Rd Wr P → (f₂ i g₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q) :
    ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (l.foldr f₁ k₁ m₁).AllAcc Rd Wr P → (l.foldr f₂ k₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem loadMasked_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.loadMasked addr n mask ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).loadMasked addr n mask ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_frame _ hret (fun _ _ _ hg _ _ _ hf1 h1 =>
    ite_All (fun h2 => load_frame hf1 _ n (fun _ _ _ hf2 h3 => hg _ _ _ hf2 h3) h2)
      (fun h2 => hg _ _ _ hf1 h2) h1) _ _ _ hf h

private theorem storeMasked_frame {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ m₁).AllAcc Rd Wr P → (ret₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (m.storeMasked addr n mask v ret₁).AllAcc Rd Wr P) :
    (({ m with dmem := d₂ }).storeMasked addr n mask v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.storeMasked at h ⊢
  exact foldr_frame' _ hret (fun _ _ _ hg _ _ hf1 h1 =>
    ite_All (fun h2 => store_frame hf1 _ _ (fun _ _ hf2 h3 => hg _ _ hf2 h3) h2)
      (fun h2 => hg _ _ hf1 h2) h1) _ _ hf h

-- A failed alternative of the step tactic below, tried on a 512-bit operation, evaluates `2 ^ 512`
-- while it unifies.
set_option exponentiation.threshold 600 in
set_option maxRecDepth 4000 in
private theorem avxOperation_interp_frame [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁).AllAcc Rd Wr P) :
    (op.interp p { m with dmem := d₂ } next₂).AllAcc Rd Wr Q := by
  cases op
  all_goals
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg,
      MachineData.setReg] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_frame _ _ p _ hf hnext h
      | with_reducible exact setAvxLegacy_frame _ _ p _ hf hnext h
      | with_reducible exact set_frame _ _ p hf hnext h
      | with_reducible exact store_frame hf _ _ hnext h
      | with_reducible exact storeMasked_frame hf _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_frame _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine avxShiftCount_frame _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine regOrMem_frame _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLow_frame _ _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interp64_frame _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLowBytes_frame _ _ p (by first | decide | omega | exact lowBytes_lt _ _ _) hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine load_frame hf _ _ ?_ h; intro _ _ _ hf h)
      | (with_reducible refine loadMasked_frame hf _ _ _ ?_ h; intro _ _ _ hf h)
    first
    | done
    | (refine hnext _ _ ?_ h; exact hf)

private theorem directive_interp_frame [Kraken.Labels]
    (d : Directive) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (next₁ m₁).AllAcc Rd Wr P → (next₂ { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (jmp₁ a m₁).AllAcc Rd Wr P → (jmp₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (d.interp m p next₁ jmp₁).AllAcc Rd Wr P) :
    (d.interp { m with dmem := d₂ } p next₂ jmp₂).AllAcc Rd Wr Q := by
  cases d with
  | label _ => exact hnext _ _ hf h
  | instr i =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.AllAcc] at h ⊢
    cases i with
    | regular addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact operation_interp_frame op p hf hnext hjmp h
    | avx addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact avxOperation_interp_frame op p hf hnext h
  | byteArray bs =>
    unfold Directive.interp at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ _ hf h
    | succ _ => exact False.elim h
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact hnext _ _ hf h
      · rename_i hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases pad with
        | none => exact False.elim h
        | some b =>
          dsimp only at h ⊢
          split at h
          · rename_i hb
            simp only [hb, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
            exact hnext _ _ hf h
          · exact False.elim h
  | nop _ =>
    dsimp only [Directive.interp, Kraken.Effects.AllAcc] at h ⊢
    exact hnext _ _ hf h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
      exact hnext _ _ hf h

private theorem directives_interp_frame [Kraken.Labels]
    (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData} {d₂ : DataMem}
    (hf : Ag Rd Wr m.dmem d₂)
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁ d₂', Ag Rd Wr m₁.dmem d₂' →
      (ret₁ a m₁).AllAcc Rd Wr P → (ret₂ a { m₁ with dmem := d₂' }).AllAcc Rd Wr Q)
    (h : (Directives.interp ds m pc ret₁).AllAcc Rd Wr P) :
    (Directives.interp ds { m with dmem := d₂ } pc ret₂).AllAcc Rd Wr Q := by
  induction ds generalizing pc m d₂ with
  | nil => exact hret pc m d₂ hf h
  | cons hd tl ih =>
    unfold Directives.interp at h ⊢
    exact directive_interp_frame hd.directive ⟨pc, pc + .ofNat hd.size⟩ hf
      (fun m₁ d₂' hf' h' => ih (pc + .ofNat hd.size) hf' h') hret h

/-- **The read frame**: a step whose accesses are within `Rd` and `Wr` (`step1Acc`) does the same from any memory
that agrees on the bytes of `Rd` and `Wr`: from `{ m with dmem := d₂ }` it is a step of the same kind, whose every
end is an end of the step from `m` with a memory that again agrees on them. -/
theorem step1Acc_agree [Host] {m : MachineData} {pc : Int64} {d₂ : DataMem} {P : MachineState → Prop}
    (hf : Ag Rd Wr m.dmem d₂) (hstep : Sym.step1Acc Rd Wr Host.exe ⟨m, pc⟩ P) :
    Sym.step1Acc Rd Wr Host.exe ⟨{ m with dmem := d₂ }, pc⟩ fun st ↦
      ∃ m₁, P ⟨m₁, st.pc⟩ ∧ Ag Rd Wr m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem } := by
  unfold Sym.step1Acc Executable.step at hstep ⊢
  exact directives_interp_frame _ pc hf
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun a m₁ d₂' hf' h' => ⟨m₁, h', hf', rfl⟩) hstep

/-- `AllAcc` for a weaker post. -/
theorem _root_.Kraken.Effects.AllAcc.post {e : Effects} {P P' : MachineState → Prop} (hP : ∀ s, P s → P' s)
    (h : e.AllAcc Rd Wr P) : e.AllAcc Rd Wr P' := by
  induction e with
  | done a => exact hP a h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

end

end

end NativeRustcX64
