import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimRun
import ProverAsm.Runtime.OnceCell

/-!
# Site 36's `Once` cell as a shared word (the third class's first example)

The futex `Once` word of a cell `O` (`ProverAsm.Runtime.OnceCell`: the word at `O.a`, the value's bytes `O.V`, the
value's blocks `O.H d` read off memory) as a `Gen.ShW` (`onceW`): its 4 bytes, little-endian (`wordOf`); the protocol
INCOMPLETE `3` → RUNNING `1` → QUEUED `5` (a waiter's bit) → COMPLETE `0`, or RUNNING → COMPLETE (`onceMv`); the
guarded bytes the value's, the published bytes the value's and its blocks'.

- `once_shOk`: a site whose one shared word is `onceW O` meets `Gen.ShOk`, from the cell's `read`
  (`OnceCell.Ok.read`: the blocks are read off the value's bytes and the blocks') and the layout's facts on the word's
  and the value's bytes;
- two claims on the one word: whatever the other claims do between two of a claim's steps (`Gen.ShR`), a claim that
  saw the word RUNNING or QUEUED sees it RUNNING, QUEUED or COMPLETE (`once_rely_run`: the premise of C12.15's
  `onceWaiterResumes`), and a claim that saw it COMPLETE sees it COMPLETE with the value and its blocks as they were
  (`once_rely_done`: the premise `dlogOnceAcquire` asks of the reader's view).
-/

namespace ProverAsm.Threads.Inv

open ProverAsm.Threads ProverAsm.Runtime NativeRustcX64

/-- **The futex `Once` word's protocol**: INCOMPLETE `3` → RUNNING `1` (the winner's `lock cmpxchg`), RUNNING →
QUEUED `5` (a waiter's `lock cmpxchg`), RUNNING or QUEUED → COMPLETE `0` (the winner's `xchg`). -/
def onceMv (a a' : Nat) : Prop := a = 3 ∧ a' = 1 ∨ a = 1 ∧ a' = 5 ∨ (a = 1 ∨ a = 5) ∧ a' = 0

/-- The 4-byte little-endian word at `a` of the bytes `f` (`wordOf` through `x64Rd`). -/
def onceV (a : BitVec 64) (f : BitVec 64 → Option UInt8) : Nat :=
  ((List.range 4).map fun i ↦ ((f (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum

/-- **The cell's `Once` word as a shared word**: its waiters sleep on its address at QUEUED `5`. -/
def onceW (O : OnceCell) : Gen.ShW where
  b := InRange O.a 4
  v := onceV O.a
  mv := onceMv
  inc a := a = 3
  done a := a = 0
  g := O.V
  pub f x := O.V x ∨ ∃ d : DataMem, (∀ q, d.get? q = f q) ∧ InWords (O.H d) x
  fa := O.a
  q a := a = 5

theorem onceV_byte (O : OnceCell) (d : DataMem) : (onceW O).v (x64Rd.byte d) = wordOf d O.a 4 := rfl

section
variable {O : OnceCell}
  (hread : ∀ d d' : DataMem, (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d)
include hread

/-- What a memory `d` publishes: the value's bytes and its blocks. -/
theorem once_pub (d : DataMem) (x : BitVec 64) : (onceW O).pub (x64Rd.byte d) x ↔ O.V x ∨ InWords (O.H d) x := by
  refine ⟨fun h ↦ h.imp_right fun ⟨d', hd, hx⟩ ↦ ?_, fun h ↦ h.imp_right fun hx ↦ ⟨d, fun _ ↦ rfl, hx⟩⟩
  rwa [hread d d' fun q _ ↦ hd q] at hx

omit hread in
theorem onceV_congr {f f' : BitVec 64 → Option UInt8} (h : ∀ x, InRange O.a 4 x → f x = f' x) :
    onceV O.a f = onceV O.a f' := by
  unfold onceV
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi : i < 4 := List.mem_range.mp hi
  rw [h]
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- **A site whose one shared word is the cell's `Once` word meets `Gen.ShOk`.** -/
theorem once_shOk {C : Gen.Cls MachineState} {P : Gen.Site} (hns : P.ns = 1) (hsh : P.sh 0 = onceW O)
    (hword : ∀ q, InRange O.a 4 q → ¬ O.V q)
    (hoff : ∀ x, InRange O.a 4 x ∨ O.V x → ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x))
    (hro : ∀ x, O.V x → ¬ C.ro x) (hV : ∃ x, O.V x) : Gen.ShOk x64Rd C P := by
  have h0 : ∀ {k}, k < P.ns → P.sh k = onceW O := fun hk ↦ by rw [hns] at hk; rw [Nat.lt_one_iff.mp hk, hsh]
  refine ⟨fun k hk m m' h ↦ ?_, fun k hk m m' h ↦ ?_, fun k hk a a' ha hm ↦ ?_, fun k hk a a' ha hm ↦ ?_,
    fun k hk a ha ↦ ?_, fun k hk x hx ↦ ?_, fun k hk x hx ↦ ?_, fun k hk k' hk' hne ↦ ?_, fun k hk k' hk' hne ↦ ?_,
    fun k hk a ha ↦ ?_, fun k hk f x hx ↦ ?_, fun k hk ↦ ?_⟩
  all_goals first | (rw [hns] at hk hk'; omega) | rw [h0 hk] at *
  · exact onceV_congr h
  · have hH : O.H m' = O.H m := hread m m' fun q hq ↦ (h q ((once_pub hread m q).mpr hq)).symm
    funext x
    exact propext ((once_pub hread m x).trans (by rw [← hH]; exact (once_pub hread m' x).symm))
  · change a = 0 at ha; change onceMv a a' at hm; unfold onceMv at hm; omega
  · change ¬ a = 3 at ha; change onceMv a a' at hm; change ¬ a' = 3; unfold onceMv at hm; omega
  · change a = 0 at ha; change ¬ a = 3; omega
  · exact hoff x hx
  · refine ⟨hro x hx, fun ⟨k', hk', hb⟩ ↦ hword x ?_ hx⟩
    rw [h0 hk'] at hb; exact hb
  · change a = 5 at ha; change ¬ a = 3 ∧ ¬ a = 0; omega
  · exact .inl hx
  · exact hV

/-! ## Two claims on the one word -/

variable {C : Gen.Cls MachineState} {P : Gen.Site} (hns : P.ns = 1) (hsh : P.sh 0 = onceW O)
include hns hsh

omit hread in
/-- **A claim that saw the word RUNNING or QUEUED sees it RUNNING, QUEUED or COMPLETE** after any moves of the other
claims (`onceWaiterResumes`' premise on the word). -/
theorem once_rely_run {m m' : DataMem} (h : Gen.ShR x64Rd P m m')
    (hr : wordOf m O.a 4 = 1 ∨ wordOf m O.a 4 = 5) :
    wordOf m' O.a 4 = 0 ∨ wordOf m' O.a 4 = 1 ∨ wordOf m' O.a 4 = 5 := by
  have hrl := (h 0 (by omega)).1
  rw [hsh, onceV_byte, onceV_byte] at hrl
  refine hrl.keep (p := fun a ↦ a = 0 ∨ a = 1 ∨ a = 5) (fun a a' _ hm ↦ ?_) (by omega)
  change onceMv a a' at hm; unfold onceMv at hm; omega

/-- **A claim that saw the word COMPLETE sees it COMPLETE, and the value and its blocks as they were**, after any
moves of the other claims: what `dlogOnceAcquire` asks of the reader's view (the winner's value, by `HeldOk.pub_view`
and the locked completion). -/
theorem once_rely_done {m m' : DataMem} (h : Gen.ShR x64Rd P m m') (hd : wordOf m O.a 4 = 0) :
    wordOf m' O.a 4 = 0 ∧ O.H m' = O.H m ∧ ∀ q, O.V q ∨ InWords (O.H m) q → m'.get? q = m.get? q := by
  obtain ⟨hrl, hpub⟩ := h 0 (by omega)
  rw [hsh, onceV_byte, onceV_byte] at hrl
  rw [hsh, onceV_byte] at hpub
  have hag : ∀ q, O.V q ∨ InWords (O.H m) q → m'.get? q = m.get? q := fun q hq ↦
    (hpub hd q ((once_pub hread m q).mpr hq)).symm
  refine ⟨hrl.keep (p := fun a ↦ a = 0) (fun a a' ha hm ↦ ?_) hd, hread m m' hag, hag⟩
  change onceMv a a' at hm; unfold onceMv at hm; omega

end

end ProverAsm.Threads.Inv
