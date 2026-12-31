module

public import ProverAsm.Runtime.X64.Eprint.SiteCall
public import ProverAsm.Runtime.X64.Eprint.StrTo

/-!
# A text as an argument of a message in the caller's frame

- `TextBuf`: the text's bytes, which the caller's frame does not hold and the call does not write (`FrameRead`).
- `TextObj`: the value at `p` has the address `q` of a text at `o` and its length `len` at `o + 8`; the value is mapped, and each of its bytes is of `FrameRead`.
- `TextObj.is`, `TextObj.foot`: the hypotheses `site_call` takes of a `textArg`.
- `TextObj.ofFrame`: a value in the caller's frame, before the message's words.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)

@[expose] public section

/-- **A text's bytes** at `q`, `len` of them, for a message whose `n` words are at `a` from RSP. -/
structure TextBuf [Kraken.Labels] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (a n : Nat) (q len : BitVec 64) : Prop where
  mapped : Mapped m.dmem q len.toNat
  room : NoWrap q len.toNat
  read : ∀ x, InRange q len.toNat x → FrameRead σ S L tb m a n x

/-- **A text as an argument**: the value at `p` holds the text's address `q` at `o` and its length `len` at `o + 8`. -/
structure TextObj [Kraken.Labels] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (a n o : Nat) (p q len : BitVec 64) : Prop where
  addr : WordAt m.dmem (p + BitVec.ofNat 64 o) 8 q.toNat
  size : WordAt m.dmem (p + BitVec.ofNat 64 (o + 8)) 8 len.toNat
  mapped : Mapped m.dmem p (o + 16)
  room : NoWrap p (o + 16)
  value : ∀ x, InRange p (o + 16) x → FrameRead σ S L tb m a n x
  buf : TextBuf σ S L tb m a n q len

variable [Kraken.Labels] {rt : Runtime} {S L a n o off : Nat} {σ : RtState} {tb p q len : BitVec 64} {m : MachineData} {f : Label}

theorem TextObj.is (h : TextObj σ S L tb m a n o p q len) : (textArg f o p q len).Is m.dmem :=
  ⟨⟨h.mapped, h.room, h.addr, h.size⟩, h.buf.mapped, h.buf.room⟩

theorem TextObj.foot (h : TextObj σ S L tb m a n o p q len) : ∀ x, (textArg f o p q len).foot x → FrameRead σ S L tb m a n x := fun x hx ↦
  hx.elim (h.value x) (h.buf.read x)

/-- **A text's value in the caller's frame**, `off` from RSP, below the message's words. -/
theorem TextObj.ofFrame (h : Site rt S σ tb L m) (hoff : off + o + 16 ≤ a) (hl : a + 16 * n ≤ L) (hn0 : 0 < n)
    (ha : WordAt m.dmem (rspOf m + BitVec.ofNat 64 (off + o)) 8 q.toNat) (hn : WordAt m.dmem (rspOf m + BitVec.ofNat 64 (off + (o + 8))) 8 len.toNat)
    (hb : TextBuf σ S L tb m a n q len) : TextObj σ S L tb m a n o (rspOf m + BitVec.ofNat 64 off) q len := by
  have h3 := h.room
  unfold NoWrap at h3
  refine ⟨by rwa [addr_add], by rwa [addr_add], fun i hi ↦ ?_, by unfold NoWrap; rw [toNat_add_of_lt (by omega)]; omega, fun x hx ↦ ?_, hb⟩
  · rw [addr_add]
    exact (h.frame (off + i) (by omega)).1
  · obtain ⟨i, hi, rfl⟩ := inRange_off hx
    refine .inr ⟨?_, fun hr ↦ ?_⟩
    · rw [addr_add]
      exact inRange_at h.room (by omega)
    · rw [addr_add] at hr
      have e1 : (rspOf m + BitVec.ofNat 64 a).toNat = (rspOf m).toNat + a := toNat_add_of_lt (by omega)
      have e2 : (rspOf m + BitVec.ofNat 64 (off + i)).toNat = (rspOf m).toNat + (off + i) := toNat_add_of_lt (by omega)
      rw [Sym.inRange_iff (by omega : (rspOf m + BitVec.ofNat 64 a).toNat + 16 * n ≤ 2 ^ 64)] at hr
      omega

end

end ProverAsm.Runtime.Eprint
