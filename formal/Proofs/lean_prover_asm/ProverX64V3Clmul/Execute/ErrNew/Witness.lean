module

public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Runtime.Witness
import ProverAsm.Heavy

/-!
# `ExecError::new`'s precondition is satisfiable

`errNewPre_witness`: one concrete call meets `ErrNewPre` with `S = 160` (the end theorem's
`S' + 144` for `S' = 16`): the runtime whose invariant always holds, owning `0xA000` to `0xB000`;
the runtime's GOT slots from `0` (`ProverAsm.Runtime.Witness.got`), each holding the runtime
functions' address `0x3000`; `<unknown fn>` at `0x3200`, the line template at `0x3210` and
`Stream::pop`'s three templates at `0x3220`, `0x3240`, `0x3280`, `format_inner`'s two constants (the
decimal digits, `String`'s `fmt::Write` table) at `0x3300` and `0x3400`, their bytes `errConsts`'; `out`
at `0x1000` (104 bytes), the fault at `0x1100` (72 bytes), the program at `0x1200` (its header at
`0x1220`: no functions, no lines), the stack of 160 bytes below RSP `0x2008` and the return
address.
-/

namespace ProverX64V3Clmul.Execute.ErrNew.Witness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute (unknownFnLabel lineTemplateLabel popMissingLabel popExhaustedLabel
  popLengthLabel errConsts errConstRegions ErrBytesAt ErrConstsAt)
open ProverX64V3Clmul.Hints (ConstArea)
open ProverAsm.Runtime.Witness (store get?_store_in get?_store_out isSome_store_iff
  wordAt_store_self wordAt_store_other got got_get trivialRuntime trivial_inv)

@[expose] public section

/-- The runtime's GOT slots: the `j`-th at `8 j`; `<unknown fn>` at `0x3200`, the line template at
`0x3210`, `Stream::pop`'s templates at `0x3220`, `0x3240`, `0x3280`, the decimal digits at `0x3300`,
`String`'s `fmt::Write` table at `0x3400`; every other label at
`0x3000`. -/
def wAddr (l : Label) : Int64 :=
  if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
  else if l = unknownFnLabel then 0x3200 else if l = lineTemplateLabel then 0x3210
  else if l = popMissingLabel then 0x3220 else if l = popExhaustedLabel then 0x3240
  else if l = popLengthLabel then 0x3280 else if l = fmtDigitsLabel then 0x3300
  else if l = strWriteVtLabel then 0x3400 else 0x3000

/-- The labels at `wAddr`. -/
@[instance_reducible] def wLabels : Kraken.Labels := ⟨fun l ↦ some (wAddr l)⟩

attribute [local instance high] wLabels

theorem wlabel (l : Label) : Kraken.label! l = wAddr l :=
  Kraken.Labels.label!_of_label? (a := wAddr l) rfl

theorem addr_unknown : addrOf unknownFnLabel = 0x3200#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_tmpl : addrOf lineTemplateLabel = 0x3210#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_miss : addrOf popMissingLabel = 0x3220#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_exh : addrOf popExhaustedLabel = 0x3240#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_len : addrOf popLengthLabel = 0x3280#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_dig : addrOf fmtDigitsLabel = 0x3300#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_vt : addrOf strWriteVtLabel = 0x3400#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_drop : addrOf stringDropLabel = 0x3000#64 := by
  rw [addrOf, wlabel]; decide

theorem addr_writeStr : addrOf writeStrLabel = 0x3000#64 := by
  rw [addrOf, wlabel]; decide

/-- The runtime functions' labels: at `0x3000`. -/
theorem syms_addr : ∀ l ∈ runtimeSyms, wAddr l = 0x3000 := by decide

theorem got_labels : ∀ l ∈ runtimeSyms,
    (wAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 13 := by
  decide

theorem gotAddr_eq {l : Label} (h : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  rw [gotAddr, wlabel]
  exact (got_labels l h).1

theorem gotAddr_add {l : Label} (h : l ∈ runtimeSyms) (i : Nat) :
    gotAddr l + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l + i) := by
  have := (got_labels l h).2
  rw [gotAddr_eq h]
  bv_omega

theorem got_pairwise : runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) :=
  gotPairwise_of (base := 0) fun l hl ↦ by
    have := (got_labels l hl).2
    rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A list of bytes as a little-endian number. -/
def leVal (bs : List UInt8) : Nat := bs.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- The bytes of `<unknown fn>`, of the line template and of `Stream::pop`'s three templates. -/
def unkBytes : List UInt8 := [60, 117, 110, 107, 110, 111, 119, 110, 32, 102, 110, 62]
def tmplBytes : List UInt8 := [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0]
def missBytes : List UInt8 := [19, 110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116,
  114, 101, 97, 109, 32, 96, 192, 1, 96, 0]
def exhBytes : List UInt8 := [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97,
  109, 32, 96, 192, 25, 96, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 40, 110, 101, 101,
  100, 115, 32, 101, 110, 116, 114, 121, 32, 192, 6, 44, 32, 104, 97, 115, 32, 192, 1, 41, 0]
def lenBytes : List UInt8 := [9, 119, 105, 116, 110, 101, 115, 115, 32, 96, 192, 8, 96, 32, 101,
  110, 116, 114, 121, 32, 192, 7, 32, 104, 111, 108, 100, 115, 32, 192, 25, 32, 118, 97, 108, 117,
  101, 115, 44, 32, 116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32,
  192, 0]

theorem errConsts_eq : errConsts = [(unknownFnLabel, unkBytes), (lineTemplateLabel, tmplBytes),
    (popMissingLabel, missBytes), (popExhaustedLabel, exhBytes), (popLengthLabel, lenBytes),
    (fmtDigitsLabel, fmtDigits), (strWriteVtLabel, strWriteVtBytes)] :=
  rfl

/-- The first 32 bytes of `String`'s `fmt::Write` table: `0x3000` (its drop glue), its size, its alignment, `0x3000`
(`write_str`). -/
def vtBytes : List UInt8 := [0, 0x30, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
  0, 0x30, 0, 0, 0, 0, 0, 0]

theorem vt_eq : strWriteVtBytes = vtBytes := by
  unfold strWriteVtBytes labelBytes
  rw [addr_drop, addr_writeStr]
  decide +kernel

theorem dig_digits : ∀ i (h : i < fmtDigits.length), UInt8.ofNat (leVal fmtDigits / 256 ^ i) =
    fmtDigits[i] := by decide +kernel

theorem vt_digits : ∀ i (h : i < strWriteVtBytes.length), UInt8.ofNat (leVal vtBytes / 256 ^ i) =
    strWriteVtBytes[i] := by
  rw [vt_eq]
  decide +kernel

theorem unk_digits : ∀ i (h : i < unkBytes.length), UInt8.ofNat (leVal unkBytes / 256 ^ i) =
    unkBytes[i] := by decide

theorem tmpl_digits : ∀ i (h : i < tmplBytes.length), UInt8.ofNat (leVal tmplBytes / 256 ^ i) =
    tmplBytes[i] := by decide

theorem miss_digits : ∀ i (h : i < missBytes.length), UInt8.ofNat (leVal missBytes / 256 ^ i) =
    missBytes[i] := by decide +kernel

theorem exh_digits : ∀ i (h : i < exhBytes.length), UInt8.ofNat (leVal exhBytes / 256 ^ i) =
    exhBytes[i] := by decide +kernel

theorem len_digits : ∀ i (h : i < lenBytes.length), UInt8.ofNat (leVal lenBytes / 256 ^ i) =
    lenBytes[i] := by decide +kernel

/-- The memory: the GOT; the program's header (`fn_ranges` at `0x1300`, empty; `src_lines` at
`0x1300`, empty); `out`; the fault; the stack; the five strings; `format_inner`'s constants. -/
def mem : DataMem :=
  store (store (store (store (store (store (store (store (store (store (store (store (store (store (store got
    0x1220#64 0x1300 8) 0x1228#64 0 8) 0x1230#64 0 8) 0x1238#64 0x1300 8) 0x1240#64 0 8)
    0x1000#64 0 104) 0x1100#64 0 72) (0x2008#64 - 160#64) 0 168) 0x3200#64 (leVal unkBytes) 12)
    0x3210#64 (leVal tmplBytes) 13) 0x3220#64 (leVal missBytes) 24) 0x3240#64 (leVal exhBytes) 56)
    0x3280#64 (leVal lenBytes) 58) 0x3300#64 (leVal fmtDigits) 200) 0x3400#64 (leVal vtBytes) 32

/-- `ExecError::new(out = 0x1000, program = 0x1200, pc = 7, &fault = 0x1100)`. -/
def mW : MachineData where
  regs := { rsp := 0x2008, rdi := 0x1000, rsi := 0x1200, rdx := 7, rcx := 0x1100 }
  dmem := mem

/-- The runtime owns `0xA000` to `0xB000`; no block is live. -/
def σW : RtState := ⟨fun p ↦ 0xA000 ≤ p.toNat ∧ p.toNat < 0xB000, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

theorem rspW : rspOf mW = 0x2008#64 := rfl

theorem stackOkW : StackOk mW 160 := by
  refine ⟨by rw [rspW]; decide, by rw [rspW]; decide, fun i hi ↦ ?_⟩
  rw [rspW]
  change (mem.get? _).isSome
  unfold mem
  mapped_byte

/-- The stack and the return address, by their addresses. -/
theorem scr_iff {p : BitVec 64} (h : scratchRet mW 160 p) :
    0x1F68 ≤ p.toNat ∧ p.toNat < 0x2010 := by
  change (p - (rspOf mW - BitVec.ofNat 64 160)).toNat < 160 + 8 at h
  rw [rspW] at h
  bv_omega

theorem gotByte {k : Nat} (hk : k < 104) :
    mem.get? (BitVec.ofNat 64 k) = some (UInt8.ofNat (0x3000 / 256 ^ (k % 8))) := by
  unfold mem
  got_byte

theorem gotSlotsW : GotSlots σW mem := by
  refine ⟨fun l hl ↦ ?_, fun b hb ↦ by simp [σW] at hb, got_pairwise⟩
  have := (got_labels l hl).2
  rw [wlabel, syms_addr l hl]
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [gotAddr_add hl i, gotByte (by omega), show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega]
    rfl
  · unfold NoWrap
    rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [gotAddr_add hl i]
    simp only [σW]
    bv_omega

theorem rtPreW : RtPre trivialRuntime 160 σW mW :=
  ⟨stackOkW, trivial_inv, ⟨fun _ h ↦ by simp [σW] at h, .nil, fun _ h ↦ by simp [σW] at h⟩,
    fun _ hp ↦ by have := scr_iff hp; simp only [σW]; omega, gotSlotsW,
    fun l hl i hi hp ↦ by
      have := (got_labels l hl).2
      have := scr_iff hp
      rw [gotAddr_add hl i] at this
      bv_omega⟩

/-- A range of the call: data memory that does not wrap around, apart from the stack, none of the
runtime's. -/
theorem constArea {a : BitVec 64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64)
    (hlo : 0x2010 ≤ a.toNat ∨ a.toNat + n ≤ 0x1F68) (hown : a.toNat + n ≤ 0xA000) :
    ConstArea σW mW 160 a n := by
  refine ⟨hnw, ?_, fun i hi h ↦ ?_⟩
  · unfold Apart
    rw [rspW]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [σW] at h
    bv_omega

theorem hdr_words : WordAt mem (0x1200#64 + 32#64) 8 0x1300 ∧ WordAt mem (0x1200#64 + 40#64) 8 0 ∧
    WordAt mem (0x1200#64 + 56#64) 8 0x1300 ∧ WordAt mem (0x1200#64 + 64#64) 8 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show WordAt mem 0x1220#64 8 0x1300
    unfold mem; word_at
  · show WordAt mem 0x1228#64 8 0
    unfold mem; word_at
  · show WordAt mem 0x1238#64 8 0x1300
    unfold mem; word_at
  · show WordAt mem 0x1240#64 8 0
    unfold mem; word_at

theorem hdr_mapped : Mapped mem (0x1200#64 + 32#64) 40 := by
  intro i hi
  unfold mem
  have : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨ 32 ≤ i ∧ i < 40 := by omega
  rcases this with h | h | h | h | h <;> mapped_byte

theorem sitesW : SitesAt mem 0x1200#64 := by
  obtain ⟨h32, h40, h56, h64⟩ := hdr_words
  exact ⟨0x1300, 0, 0x1300, 0, h32, h40, h56, h64, hdr_mapped, by unfold NoWrap; decide,
    fun i hi ↦ absurd hi (by omega), by unfold NoWrap; decide, fun i hi ↦ absurd hi (by omega),
    by unfold NoWrap; decide, fun i hi ↦ absurd hi (by omega)⟩

theorem sitesOffW : SitesOff σW mW 160 0x1200#64 := by
  have hfoot : ∀ q, sitesFoot mem 0x1200#64 q → ∃ j < 40, q = 0x1200#64 + 32#64 + BitVec.ofNat 64 j := by
    rintro q (h | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
    · exact h
    · obtain rfl : fl = 0 := hfl.2.symm.trans hdr_words.2.1.2
      obtain rfl : ll = 0 := hll.2.symm.trans hdr_words.2.2.2.2
      rcases h with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩ <;> omega
  intro q hq
  obtain ⟨j, hj, rfl⟩ := hfoot q (by exact hq)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [σW] at h
    bv_omega
  · have := scr_iff h
    bv_omega

theorem errConstsW : ErrConstsAt σW mW 160 := by
  refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
  · rw [errConsts_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro i hi
      simp only [unkBytes, List.length_cons, List.length_nil] at hi
      show mem.get? (addrOf unknownFnLabel + BitVec.ofNat 64 i) = _
      rw [addr_unknown, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_in (by decide) (by bv_omega),
        show (0x3200#64 + BitVec.ofNat 64 i - 0x3200#64).toNat = i by bv_omega]
      exact congrArg some (unk_digits i (by rw [show unkBytes.length = 12 from rfl]; exact hi))
    · intro i hi
      simp only [tmplBytes, List.length_cons, List.length_nil] at hi
      show mem.get? (addrOf lineTemplateLabel + BitVec.ofNat 64 i) = _
      rw [addr_tmpl, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_in (by decide) (by bv_omega),
        show (0x3210#64 + BitVec.ofNat 64 i - 0x3210#64).toNat = i by bv_omega]
      exact congrArg some (tmpl_digits i (by rw [show tmplBytes.length = 13 from rfl]; exact hi))
    · intro i hi
      simp only [missBytes, List.length_cons, List.length_nil] at hi
      show mem.get? (addrOf popMissingLabel + BitVec.ofNat 64 i) = _
      rw [addr_miss, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_in (by decide) (by bv_omega),
        show (0x3220#64 + BitVec.ofNat 64 i - 0x3220#64).toNat = i by bv_omega]
      exact congrArg some (miss_digits i (by rw [show missBytes.length = 24 from rfl]; exact hi))
    · intro i hi
      simp only [exhBytes, List.length_cons, List.length_nil] at hi
      show mem.get? (addrOf popExhaustedLabel + BitVec.ofNat 64 i) = _
      rw [addr_exh, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
        get?_store_in (by decide) (by bv_omega),
        show (0x3240#64 + BitVec.ofNat 64 i - 0x3240#64).toNat = i by bv_omega]
      exact congrArg some (exh_digits i (by rw [show exhBytes.length = 56 from rfl]; exact hi))
    · intro i hi
      simp only [lenBytes, List.length_cons, List.length_nil] at hi
      show mem.get? (addrOf popLengthLabel + BitVec.ofNat 64 i) = _
      rw [addr_len, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_out (by decide) (by bv_omega), get?_store_in (by decide) (by bv_omega),
        show (0x3280#64 + BitVec.ofNat 64 i - 0x3280#64).toNat = i by bv_omega]
      exact congrArg some (len_digits i (by rw [show lenBytes.length = 58 from rfl]; exact hi))
    · intro i hi
      have hi' : i < 200 := Nat.lt_of_lt_of_eq hi fmtDigits_length
      show mem.get? (addrOf fmtDigitsLabel + BitVec.ofNat 64 i) = _
      rw [addr_dig, mem, get?_store_out (by decide) (by bv_omega),
        get?_store_in (by decide) (by bv_omega),
        show (0x3300#64 + BitVec.ofNat 64 i - 0x3300#64).toNat = i by bv_omega]
      exact congrArg some (dig_digits i hi)
    · intro i hi
      have hi' : i < 32 := Nat.lt_of_lt_of_eq hi strWriteVtBytes_length
      show mem.get? (addrOf strWriteVtLabel + BitVec.ofNat 64 i) = _
      rw [addr_vt, mem, get?_store_in (by decide) (by bv_omega),
        show (0x3400#64 + BitVec.ofNat 64 i - 0x3400#64).toNat = i by bv_omega]
      exact congrArg some (vt_digits i hi)
  · simp only [errConstRegions, errConsts_eq, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [addr_unknown]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_tmpl]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_miss]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_exh]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_len]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_dig, fmtDigits_length]
      exact constArea (by decide) (by decide) (by decide)
    · rw [addr_vt, strWriteVtBytes_length]
      exact constArea (by decide) (by decide) (by decide)

/-- **`ExecError::new`'s precondition holds** on `mW`, with the runtime `trivialRuntime` at `σW`
and 160 bytes of stack. -/
theorem errNewPre_witness : ErrNewPre trivialRuntime 160 σW mW := by
  have houtM : Mapped mem 0x1000#64 104 := fun i hi ↦ by unfold mem; mapped_byte
  have hfltM : Mapped mem 0x1100#64 72 := fun i hi ↦ by unfold mem; mapped_byte
  refine ⟨rtPreW, rfl, by rw [rspW]; decide, ⟨houtM, by unfold NoWrap; decide,
    fun p ⟨r, hr, hp⟩ h ↦ ?_, fun l hl i hi h ↦ ?_, ?_⟩, hfltM,
    constArea (by decide) (by decide) (by decide), by unfold Apart; decide, sitesW, sitesOffW,
    errConstsW⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    simp only [σW] at h
    change (p - 0x1000#64).toNat < errBytes at hp
    unfold errBytes at hp
    bv_omega
  · have := (got_labels l hl).2
    rw [gotAddr_add hl i] at h
    change (_ - 0x1000#64).toNat < errBytes at h
    unfold errBytes at h
    bv_omega
  · unfold Apart
    rw [rspW]
    decide

end

#guard_axioms errNewPre_witness

end ProverX64V3Clmul.Execute.ErrNew.Witness
