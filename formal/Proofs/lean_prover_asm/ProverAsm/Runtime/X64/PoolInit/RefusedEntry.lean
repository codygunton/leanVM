module

public import ProverAsm.Runtime.X64.PoolInit.RefusedMessage
public import ProverAsm.Runtime.X64.PoolInit.Init
import ProverAsm.Heavy

/-!
# What the message after a refused thread needs at the entry of `POOL`'s setup (x86-64)

`StderrEntry` is a condition on the entry of the setup's closure. `StderrStart` is the same at the setup's own entry, where the caller
gives it: `stderr` is free, and the image has the words of the message. **`StderrStart.entry`** takes it to the closure.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint ProverAsm.Runtime.Eprint.PoolSite
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym (addr_add)

@[expose] public section

variable [Kraken.Labels]

/-- **A region that neither the setup nor `__eprint` writes**, from the setup's entry `m`. -/
def StartRead (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  0 < r.2 ∧ Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → OffSetup Sc σ tb m q ∧ ¬ InRegions (eprintStatics tb) q

/-- **What the setup's entry `m` has for a message on `stderr`**: `stderr` free, and not written by the setup; the statics of `__eprint`, data
memory, pairwise apart, none of the runtime's and off the setup's stack; the words of the image that `__eprint` and the message's formatting
read; the vtable of a new thread's closure; and the slot of `pthread_attr_destroy` is not `OS_FUNCTIONS`. -/
structure StderrStart (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) (cst : List (BitVec 64 × List UInt8)) : Prop where
  free : StderrFree m.dmem
  kept : ∀ q, InRange (addrOf stderrLabel) 24 q → OffSetup Sc σ tb m q
  statics : ∀ r ∈ eprintStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ¬ scratchRet m (initStack Sc) q
  apart : (eprintStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  index : StartRead Sc σ tb m (addrOf idIndexLabel, 16) ∧ WordAt m.dmem (addrOf idIndexLabel + 8#64) 8 0
  words : ∀ w ∈ writerWords, StartRead Sc σ tb m (w.1, 8) ∧ WordAt m.dmem w.1 8 w.2.toNat
  digits : StartRead Sc σ tb m (addrOf fmtDigitsLabel, 200)
  consts : ∀ x ∈ (addrOf poolTemplateLabel, fmtTemplate poolPieces) :: cst, StartRead Sc σ tb m (x.1, x.2.length) ∧ BytesAt m.dmem x.1 x.2
  vtable : StartRead Sc σ tb m (addrOf threadVtableLabel, 32) ∧ VtableWords m.dmem
  slot : ∀ q, InRange (gotAddr "pthread_attr_destroy") 8 q → ¬ InRange (addrOf hrkOsFunctions) 8 q

end

public section

variable [Kraken.Labels] {Sc : Nat} {σ : RtState} {c tb : BitVec 64} {m m1 : MachineData} {cst : List (BitVec 64 × List UInt8)}

private theorem StartRead.entry (hu : Untouched Sc σ c (addrOf poolLabel) tb m m1) {r : BitVec 64 × Nat} (h : StartRead Sc σ tb m r) :
    EntryRead Sc σ c (addrOf poolLabel) tb m1 r ∧ ∀ q, InRange r.1 r.2 q → m1.dmem.get? q = m.dmem.get? q :=
  ⟨⟨hu.ro r h.1 h.2.1 h.2.2.1 fun q hq ↦ (h.2.2.2 q hq).1, fun q hq ↦ (h.2.2.2 q hq).2⟩, fun q hq ↦ hu.keep q (h.2.2.2 q hq).1⟩

/-- **At the closure's entry** it is `StderrEntry`. -/
theorem StderrStart.entry (h : StderrStart Sc σ tb m cst) (hk : OnceKept Sc σ c m m1) :
    StderrEntry Sc σ c (addrOf poolLabel) tb m1 cst := by
  have hu : Untouched Sc σ c (addrOf poolLabel) tb m m1 := hk.untouched
  have hsm : (addrOf stderrLabel, 24) ∈ eprintStatics tb := .head _
  obtain ⟨s1, s2, -, -⟩ := h.statics _ hsm
  have se : ∀ q, InRange (addrOf stderrLabel) 24 q → m1.dmem.get? q = m.dmem.get? q := fun q hq ↦ hu.keep q (h.kept q hq)
  have hin : ∀ {a : BitVec 64} {n o w : Nat}, NoWrap a n → o + w ≤ n → ∀ j < w, InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun {a n o w} hn ho j hj ↦ by
      rw [addr_add]
      unfold NoWrap at hn
      exact inRange_ofNat (by omega) (by omega)
  have hin0 : ∀ {a : BitVec 64} {n w : Nat}, NoWrap a n → w ≤ n → ∀ j < w, InRange a n (a + BitVec.ofNat 64 j) := fun {a n w} hn ho j hj ↦ by
    unfold NoWrap at hn
    exact inRange_ofNat (by omega) (by omega)
  refine ⟨⟨h.free.owner.of_agree fun j hj ↦ se _ (hin0 s2 (Nat.le_of_ble_eq_true rfl) j hj), h.free.futex.of_agree fun j hj ↦ se _ (hin (o := 8) s2 (Nat.le_of_ble_eq_true rfl) j hj),
      h.free.count.of_agree fun j hj ↦ se _ (hin (o := 12) s2 (Nat.le_of_ble_eq_true rfl) j hj), h.free.borrow.of_agree fun j hj ↦ se _ (hin (o := 16) s2 (Nat.le_of_ble_eq_true rfl) j hj)⟩,
    ⟨hu.ro (addrOf stderrLabel, 24) (Nat.le_of_ble_eq_true rfl) s1 s2 h.kept, fun q hq hc ↦ ?_⟩, fun r hr ↦ ?_, h.apart,
    ⟨(h.index.1.entry hu).1, h.index.2.of_agree fun j hj ↦ (h.index.1.entry hu).2 _ (hin (o := 8) h.index.1.2.2.1 (show 8 + 8 ≤ 16 by decide) j hj)⟩,
    fun w hw ↦ ⟨((h.words w hw).1.entry hu).1, (h.words w hw).2.of_agree fun j hj ↦
      ((h.words w hw).1.entry hu).2 _ (hin0 (h.words w hw).1.2.2.1 (Nat.le_refl 8) j hj)⟩, (h.digits.entry hu).1,
    fun x hx ↦ ⟨((h.consts x hx).1.entry hu).1, fun j hj ↦
      (((h.consts x hx).1.entry hu).2 _ (hin0 (h.consts x hx).1.2.2.1 (Nat.le_refl _) j hj)).trans ((h.consts x hx).2 j hj)⟩⟩
  · have hosm : (addrOf hrkOsFunctions, 8) ∈ eprintStatics tb := .tail _ (.tail _ (.tail _ (.head _)))
    have h2 := (List.pairwise_cons.1 h.apart).1 (addrOf hrkOsFunctions, 8) (.tail _ (.tail _ (.head _)))
    exact PoolInit.off_of_apart h2 s2 (h.statics _ hosm).2.1 hc hq
  · obtain ⟨g1, g2, g3, g4⟩ := h.statics r hr
    exact ⟨fun j hj ↦ hk.map _ (g1 j hj), g2, g3, fun q hq ↦ ⟨(g4 q hq).1, fun hs ↦ (g4 q hq).2 (hk.stack q hs)⟩⟩

/-- **The closure's vtable** at the closure's entry. -/
theorem StderrStart.vtable_entry (h : StderrStart Sc σ tb m cst) (hk : OnceKept Sc σ c m m1) :
    (ReadOnly Sc σ c (addrOf poolLabel) tb m1 (addrOf threadVtableLabel, 32) ∧
      ∀ q, InRange (addrOf threadVtableLabel) 32 q → ¬ InRange (addrOf hrkOsFunctions) 8 q) ∧ VtableWords m1.dmem := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.vtable.1.entry hk.untouched
  have hos : (addrOf hrkOsFunctions, 8) ∈ eprintStatics tb := .tail _ (.tail _ (.tail _ (.head _)))
  exact ⟨⟨h1, fun q hq hc ↦ h2 q hq ⟨_, hos, hc⟩⟩, word_blk0 (n := 32) (by decide) (by decide) h3 h.vtable.2.1,
    word_blk (o := 8) (n := 32) (by decide) (by decide) h3 h.vtable.2.2.1, h.vtable.2.2.2⟩

end

#guard_axioms StderrStart.entry

end ProverAsm.Runtime.X64.PoolInit
