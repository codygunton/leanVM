module

public import ProverAsm.P02CertSrc.DecodeNum
import ProverAsm.Heavy

/-!
# What the old search reads off the code of a function

`rip_ref`, `got_ref`: at an operand that the verifier has matched, the search records the label that the pinned operand names, at the address that the verifier has for it.
`scan_function`: so it does over a whole function whose code is in the file (`SecCode`): it returns the function's sizes, and lists of slots and of addresses that name what the pinned code names, at the certificate's addresses.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.RdDec (IsNum decode_num decode_mono nopPadding_mono sub_of)

@[expose] public section

/-- The symbol whose import slot an operand reads. -/
def slotSym (a : AddrExpr) : Option Label :=
  match a.base with
  | some .rip => match a.disp with
    | .sub (.label l) .after_current_instruction => gotSymOf? l
    | _ => none
  | _ => none

end

public section

variable {pc np : Nat} {adr : Label → Option Nat} {a b : AddrExpr}

private theorem num_eq {v v' : Int64} (h : (v == v') = true) : v = v' := by simpa using h

private theorem eval_none : ∀ {e : ConstExpr}, evalX64Const pc np adr e = none → x64ConstIsExternal (fun _ ↦ false) e = false
  | .label l, _ => rfl
  | .int64 _, h | .after_current_instruction, h => by cases h
  | .add a b, h | .sub a b, h => by
    unfold x64ConstIsExternal
    cases ea : evalX64Const pc np adr a with
    | none => rw [eval_none ea, Bool.false_and]
    | some x =>
      cases eb : evalX64Const pc np adr b with
      | none => rw [eval_none eb, Bool.and_false]
      | some y => simp [evalX64Const, ea, eb] at h

/-- A matched operand relative to RIP, in numbers. -/
private theorem same_num (hr : a.base = some .rip) (hd : ∀ v, a.disp ≠ .int64 v) (h : SameMem pc np adr a b) (hb : IsNum b) :
    b.base = some .rip ∧ ∃ v, evalX64Const pc np adr a.disp = some v ∧ b.disp = .int64 v := by
  obtain ⟨v, hv⟩ := hb
  rcases h with rfl | h
  · exact absurd hv (hd v)
  · unfold addrMatches at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, -⟩, h3⟩ := h
    refine ⟨?_, ?_⟩
    · rw [hr] at h1
      cases e : b.base with
      | none => rw [e] at h1; cases h1
      | some r => cases r with
        | reg r => rw [e] at h1; cases h1
        | rip => rfl
    · unfold constMatches at h3
      rw [hv] at h3 ⊢
      cases e : evalX64Const pc np adr a.disp with
      | none =>
        rw [e] at h3
        have h3 : x64ConstIsExternal (fun _ ↦ false) a.disp = true := h3
        rw [eval_none e] at h3
        cases h3
      | some w =>
        rw [e] at h3
        exact ⟨v, by rw [num_eq h3], rfl⟩

private theorem eval_label {l : Label} {v : Int64} (h : evalX64Const pc np adr (.sub (.label l) .after_current_instruction) = some v) :
    ∃ x, adr l = some x ∧ v = Int64.ofNat x + Int64.ofNat 0 - Int64.ofNat np := by
  cases e : adr l with
  | none => simp [evalX64Const, e] at h
  | some x => exact ⟨x, rfl, by simpa [evalX64Const, e] using h.symm⟩

private theorem eval_add {l : Label} {c v : Int64} (h : evalX64Const pc np adr (.sub (.add (.label l) (.int64 c)) .after_current_instruction) = some v) :
    ∃ x, adr l = some x ∧ v = Int64.ofNat x + c - Int64.ofNat np := by
  cases e : adr l with
  | none => simp [evalX64Const, e] at h
  | some x => exact ⟨x, rfl, by simpa [evalX64Const, e] using h.symm⟩

private theorem eval_sub {l : Label} {c v : Int64} (h : evalX64Const pc np adr (.sub (.sub (.label l) (.int64 c)) .after_current_instruction) = some v) :
    ∃ x, adr l = some x ∧ v = Int64.ofNat x - c - Int64.ofNat np := by
  cases e : adr l with
  | none => simp [evalX64Const, e] at h
  | some x => exact ⟨x, rfl, by simpa [evalX64Const, e] using h.symm⟩

/-- **The search finds a label at its address.** -/
theorem rip_ref (hf : ripForm a = true) (h : SameMem pc np adr a b) (hb : IsNum b) :
    match ripLabel a with
    | none => extractRipAddrRef np a b = none
    | some l => ∃ x v, adr l = some x ∧ extractRipAddrRef np a b = some (l, v) ∧ (4096 ≤ x → x < 2 ^ 62 → v = x) := by
  unfold ripForm at hf
  split at hf
  · next hr =>
    split at hf
    · next l hd =>
      obtain ⟨h1, v, h2, h3⟩ := same_num hr (by rw [hd]; exact fun _ h ↦ by cases h) h hb
      rw [show ripLabel a = some l by unfold ripLabel; rw [hr, hd]]
      rw [hd] at h2
      obtain ⟨x, hx, rfl⟩ := eval_label h2
      refine ⟨x, _, hx, by unfold extractRipAddrRef; rw [hr, h1, h3, hd]; rfl, fun hx1 hl ↦ ?_⟩
      rw [rip_addr (by decide) hl]
      simp
    · next l c hd =>
      obtain ⟨h1, v, h2, h3⟩ := same_num hr (by rw [hd]; exact fun _ h ↦ by cases h) h hb
      rw [show ripLabel a = some l by unfold ripLabel; rw [hr, hd]]
      rw [hd] at h2
      obtain ⟨x, hx, rfl⟩ := eval_add h2
      refine ⟨x, _, hx, by unfold extractRipAddrRef; rw [hr, h1, h3, hd]; rfl, fun hx1 hl ↦ ?_⟩
      have hc := Nat.blt_eq.mp hf
      have e : c = Int64.ofNat c.toBitVec.toNat := by
        apply Int64.toBitVec_inj.mp
        rw [Int64.toBitVec_ofNat', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have e2 : c.toInt = (c.toBitVec.toNat : Int) := by
        show c.toBitVec.toInt = _
        rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
      have h5 := rip_addr (np := np) hc hl
      rw [← e] at h5
      rw [e2, h5]
      omega
    · next l c hd =>
      obtain ⟨h1, v, h2, h3⟩ := same_num hr (by rw [hd]; exact fun _ h ↦ by cases h) h hb
      rw [show ripLabel a = some l by unfold ripLabel; rw [hr, hd]]
      rw [hd] at h2
      obtain ⟨x, hx, rfl⟩ := eval_sub h2
      refine ⟨x, _, hx, by unfold extractRipAddrRef; rw [hr, h1, h3, hd]; rfl, fun hx1 hl ↦ ?_⟩
      have hc := Nat.le_of_ble_eq_true hf
      have e : c = Int64.ofNat c.toBitVec.toNat := by
        apply Int64.toBitVec_inj.mp
        rw [Int64.toBitVec_ofNat', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have e2 : c.toInt = (c.toBitVec.toNat : Int) := by
        show c.toBitVec.toInt = _
        rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
      have h5 := rip_addr_sub (np := np) (Nat.le_trans hc hx1) hl
      rw [← e] at h5
      rw [e2, h5]
      omega
    · cases hf
  · next hr =>
    rw [show ripLabel a = none by unfold ripLabel; split <;> first | exact absurd ‹_› hr | rfl]
    show extractRipAddrRef np a b = none
    unfold extractRipAddrRef
    split <;> first | exact absurd ‹a.base = _› hr | rfl

/-- **The search finds an import slot at its address.** -/
theorem got_ref (hf : ripForm a = true) (h : SameMem pc np adr a b) (hb : IsNum b) :
    match slotSym a with
    | none => extractGotAddrRef np a b = none
    | some s => ∃ l x v, gotSymOf? l = some s ∧ adr l = some x ∧ extractGotAddrRef np a b = some (s, v) ∧ (4096 ≤ x → x < 2 ^ 62 → v = x) := by
  unfold ripForm at hf
  split at hf
  · next hr =>
    split at hf
    · next l hd =>
      obtain ⟨h1, v, h2, h3⟩ := same_num hr (by rw [hd]; exact fun _ h ↦ by cases h) h hb
      rw [show slotSym a = gotSymOf? l by unfold slotSym; rw [hr, hd]]
      rw [hd] at h2
      obtain ⟨x, hx, rfl⟩ := eval_label h2
      have e : extractGotAddrRef np a b = (gotSymOf? l).map fun s ↦ (s, (Int64.ofNat np + (Int64.ofNat x + Int64.ofNat 0 - Int64.ofNat np)).toBitVec.toNat) := by
        unfold extractGotAddrRef
        rw [hr, h1, h3, hd]
      rw [e]
      cases hs : gotSymOf? l with
      | none => rfl
      | some s => exact ⟨l, x, _, hs, hx, rfl, fun _ hl ↦ rip_addr (by decide) hl⟩
    · next l c hd =>
      rw [show slotSym a = none by unfold slotSym; rw [hr, hd]]
      show extractGotAddrRef np a b = none
      unfold extractGotAddrRef
      rw [hr, hd]
      cases b.base with
      | none => rfl
      | some r => cases r <;> rfl
    · next l c hd =>
      rw [show slotSym a = none by unfold slotSym; rw [hr, hd]]
      show extractGotAddrRef np a b = none
      unfold extractGotAddrRef
      rw [hr, hd]
      cases b.base with
      | none => rfl
      | some r => cases r <;> rfl
    · cases hf
  · next hr =>
    rw [show slotSym a = none by unfold slotSym; split <;> first | exact absurd ‹_› hr | rfl]
    show extractGotAddrRef np a b = none
    unfold extractGotAddrRef
    split <;> first | exact absurd ‹a.base = _› hr | rfl

end

#guard_axioms rip_ref
#guard_axioms got_ref

end ProverAsm.P02CertSrc
