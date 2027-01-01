module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Values
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Call
public import Elf.X64.Got

/-!
# `mu_at`'s frame

The function's stack, from its entry `m0`: `T = S + muFrame + powersFrame` bytes below the entry's
RSP (`Tt`), the frame the `muFrame` bytes of them nearest RSP, from `base m0` (`fa m0 o` its byte
`o`); its callees' stacks below the frame. What the run may write (`Wr`): the stack, `out`'s 384
bytes, and memory that was the runtime's or unmapped at the entry (`Fresh`: `powers`' buffer).

- `fa_toNat`, `fa_scratchRet`: the frame's bytes, on the entry's stack.
- `area_apart`, `area_not_stack`, `area_not_fresh`, `Area.shift`: an area of the precondition is
  apart from the stack, not `Fresh`, and an area for `powers` called from the frame.
- `keep_bytes`: bytes a `Frame` neither writes nor gives keep their values.
- `Mid`: what holds from `powers`' return to the tail call of `free`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- The stack the precondition gives. -/
abbrev Tt (S : Nat) : Nat := S + muFrame + powersFrame

/-- The frame's base: `muFrame` below the entry's RSP. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 muFrame

/-- The frame's byte `o`. -/
def fa (m0 : MachineData) (o : Nat) : BitVec 64 := base m0 + BitVec.ofNat 64 o

/-- What the run may write: the stack, `out`, and `Fresh` memory. -/
def Wr (S : Nat) (σ : RtState) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (scratch m0 (Tt S) p ∨ InRange (reg m0 .rdi) 384 p) ∨ Fresh σ m0 p

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 d d' : MachineData}

theorem MuAtPre.T (P : MuAtPre rt S σ s m0) : Tt S ≤ (rspOf m0).toNat := P.rt.1.1
theorem MuAtPre.top (P : MuAtPre rt S σ s m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := P.rt.1.2.1

theorem base_toNat (P : MuAtPre rt S σ s m0) : (base m0).toNat = (rspOf m0).toNat - 432 := by
  have := P.T
  unfold Tt muFrame powersFrame at this
  exact toNat_sub_of_le (by unfold muFrame; omega)

theorem fa_toNat (P : MuAtPre rt S σ s m0) {o : Nat} (ho : o < 440) :
    (fa m0 o).toNat = (rspOf m0).toNat - 432 + o := by
  have := P.T
  have := P.top
  unfold Tt muFrame powersFrame at *
  rw [fa, toNat_add_of_lt (by rw [base_toNat P]; omega), base_toNat P]

omit [Kraken.Labels] in
theorem fa_add (o i : Nat) : fa m0 o + BitVec.ofNat 64 i = fa m0 (o + i) := by
  rw [fa, fa, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem fa_zero : fa m0 0 = base m0 := by
  rw [fa, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem fa_scratchRet (P : MuAtPre rt S σ s m0) {o : Nat} (ho : o < 440) :
    scratchRet m0 (Tt S) (fa m0 o) := by
  have := P.T
  rw [scratchRet_iff P.T P.top, fa_toNat P ho]
  unfold Tt muFrame powersFrame at *
  omega

/-- A byte of the stack is mapped. -/
theorem stack_mapped (P : MuAtPre rt S σ s m0) {p : BitVec 64} (hp : scratchRet m0 (Tt S) p) :
    (m0.dmem.get? p).isSome = true := by
  unfold scratchRet at hp
  exact Mapped.of_inRange P.rt.1.2.2 hp

/-- A byte of the stack is not `Fresh`. -/
theorem stack_not_fresh (P : MuAtPre rt S σ s m0) {p : BitVec 64} (hp : scratchRet m0 (Tt S) p) :
    ¬ Fresh σ m0 p := by
  rintro (h | h)
  · exact P.rt.2.2.2.1 p hp h
  · exact not_isNone_of_isSome (stack_mapped P hp) h

omit [Kraken.Labels] in
/-- A byte of an area is not `Fresh`. -/
theorem area_not_fresh {T : Nat} {a p : BitVec 64} {n : Nat} (h : Area T σ m0 a n)
    (hp : InRange a n p) : ¬ Fresh σ m0 p := by
  rw [inRange_eq hp]
  rintro (h' | h')
  · exact h.2.2.2 _ hp h'
  · exact not_isNone_of_isSome (h.1 _ hp) h'

/-- An area of the precondition, as numbers: apart from the stack. -/
theorem area_apart (P : MuAtPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) :
    (rspOf m0).toNat + 8 ≤ a.toNat ∨ a.toNat + n ≤ (rspOf m0).toNat - Tt S := by
  have ha := h.2.2.1
  have hT := P.T
  unfold Apart at ha
  rw [toNat_sub_of_le (by unfold Tt at hT; exact hT)] at ha
  unfold Tt at *
  omega

/-- A byte of an area is not on the stack. -/
theorem area_not_stack (P : MuAtPre rt S σ s m0) {a p : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) (hp : InRange a n p) : ¬ scratchRet m0 (Tt S) p := by
  have ha := area_apart P h
  have hnw := h.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hp
  rw [scratchRet_iff P.T P.top]
  omega

omit [Kraken.Labels] in
/-- Byte `i` of a range. -/
theorem inRange_of_lt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- An area's byte `i`, not on the stack. -/
theorem area_not_stack' (P : MuAtPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) {i : Nat} (hi : i < n) :
    ¬ scratchRet m0 (Tt S) (a + BitVec.ofNat 64 i) :=
  area_not_stack P h (inRange_of_lt hi)

/-- **An area for `powers`**, called with RSP at the frame's base. -/
theorem Area.shift (P : MuAtPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) (hk : Kept m0.dmem d.dmem) (hr : rspOf d = base m0) :
    Area S σ d a n := by
  have ha := area_apart P h
  have hT := P.T
  have hb := base_toNat P
  refine ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, ?_, h.2.2.2⟩
  unfold Apart
  rw [hr, toNat_sub_of_le (by rw [hb]; unfold Tt muFrame powersFrame at *; omega), hb]
  unfold Tt muFrame powersFrame at *
  omega

/-- The frame's range `[o, o + n)` is apart from an area. -/
theorem area_apart_fa (P : MuAtPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) {o len : Nat} (ho : o + len ≤ 440) (hl : 0 < len) :
    Apart (fa m0 o) len a n := by
  have ha := area_apart P h
  have hT := P.T
  unfold Apart
  rw [fa_toNat P (by omega)]
  unfold Tt muFrame powersFrame at *
  omega

omit [Kraken.Labels] in
/-- **Bytes kept**: bytes that a `Frame` neither writes nor gives, not the runtime's and mapped,
keep their values. -/
theorem keep_bytes {σa σb : RtState} {W G : BitVec 64 → Prop} [Kraken.Labels]
    (hf : Frame rt σa σb W G d d') {a : BitVec 64} {bs : List UInt8} (hb : BytesAt d.dmem a bs)
    (h : ∀ i < bs.length, ¬ σa.own (a + BitVec.ofNat 64 i) ∧ ¬ W (a + BitVec.ofNat 64 i) ∧
      ¬ G (a + BitVec.ofNat 64 i)) : BytesAt d'.dmem a bs := fun i hi ↦ by
  rw [Frame.get_eq hf (h i hi).1 (h i hi).2.1 (h i hi).2.2 (by rw [hb i hi]; rfl)]
  exact hb i hi

omit [Kraken.Labels] in
/-- Bytes the same in a second memory. -/
theorem bytes_same {d0 d1 : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d0 a bs)
    (hs : ∀ i < bs.length, d1.get? (a + BitVec.ofNat 64 i) = d0.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d1 a bs := fun i hi ↦ (hs i hi).trans (h i hi)

/-- What the runtime owns after a run that gave it nothing was `Fresh`. -/
theorem own_fresh' {σc : RtState} {W : BitVec 64 → Prop}
    (hf : Frame rt σ σc W (fun _ ↦ False) m0 d) {p : BitVec 64} (h : σc.own p) : Fresh σ m0 p := by
  rcases hf.2.2.2.2.1 p h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

end

/-! ## From `powers`' return on -/

@[expose] public section

/-- **From `powers`' return to the tail call of `free`**, the runtime in `σc`, `powers`' buffer
`buf`: the run's effect a `Frame`, the buffer live and `Fresh`; in the frame `powers`' `Vec`
(`24`, `buf`, `24`) at 8, the pushed RBX and R14 at 416 and 424; the return address, `RMFE.emb` and
the GOT slots of `memcpy` and `free` as at the entry. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (buf : BitVec 64) (σc : RtState) (d : MachineData) : Prop where
  fr : Frame rt σ σc (Wr S σ m0) (fun _ ↦ False) m0 d
  live : σc.live = (buf, 576) :: σ.live
  fresh : ∀ i < 576, Fresh σ m0 (buf + BitVec.ofNat 64 i)
  w8 : KeccakF.WordAt d.dmem (fa m0 8) 24#64
  w16 : KeccakF.WordAt d.dmem (fa m0 16) buf
  w24 : KeccakF.WordAt d.dmem (fa m0 24) 24#64
  w416 : KeccakF.WordAt d.dmem (fa m0 416) (reg m0 .rbx)
  w424 : KeccakF.WordAt d.dmem (fa m0 424) (reg m0 .r14)
  ret : ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  emb : BytesAt d.dmem (addrOf rmfeLabel + 2048#64) embBytes
  got : ∀ l ∈ gotSyms, ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
    some (byteOf (Kraken.Labels.label! l).toBitVec i)

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
