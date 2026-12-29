module

public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Layout.FillJob.Inv

/-!
# The bytes that a `Memory` and an instruction are read from

`cellsAt_agree`: a `Memory`, from its 32 bytes, its pages' `Vec`'s buffer and its pages. `opAt_agree`: an instruction,
from its 48 bytes.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout LeanVM.Parameters LeanVM.Semantics

public section

variable {d d' : DataMem}

theorem inR2 (b : BitVec 64) {k j n : Nat} (h : k + j < n) : InRange b n (b + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    by
  rw [add_ofNat_add]
  exact inR b h

/-- The `m` bytes `o` into the `n` from `a` agree, when the `n` do. -/
theorem ag_off {a : BitVec 64} {n o m : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : o + m ≤ n) :
    ∀ i < m, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
  fun _ hi => hag _ (inR2 a (by omega))

/-- The first `m` bytes from `a` agree, when the `n` do. -/
theorem ag_base {a : BitVec 64} {n m : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : m ≤ n) :
    ∀ i < m, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
  fun _ hi => hag _ (inR a (by omega))

theorem usize_ag {a : BitVec 64} {n o v : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : UsizeAt d (off a o) v) (ho : o + 8 ≤ n) : UsizeAt d' (off a o) v :=
  usizeAt_agree h (ag_off hag ho)

theorem u32_ag {a : BitVec 64} {n o v : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : U32At d (off a o) v) (ho : o + 4 ≤ n) : U32At d' (off a o) v :=
  wordAt_agree h (ag_off hag ho)

theorem bytes_ag {a : BitVec 64} {n o : Nat} {bs : List UInt8} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : BytesAt d (off a o) bs) (ho : o + bs.length ≤ n) : BytesAt d' (off a o) bs :=
  bytesAt_agree h (ag_off hag ho)

/-- A `Vec`'s 24 bytes. -/
theorem vecAt_ag {a p : BitVec 64} {len : Nat} (h : VecAt d a p len)
    (hag : ∀ q, InRange a 24 q → d'.get? q = d.get? q) : VecAt d' a p len := by
  obtain ⟨cap, h0, h8, h16, hle⟩ := h
  exact ⟨cap, usizeAt_agree h0 (ag_base hag (by omega)), usize_ag hag h8 (by omega), usize_ag hag h16 (by omega),
    hle⟩

theorem cellAt_agree {b : BitVec 64} {c : ProverAsm.Model.Witness.Columns.Cell} (h : CellAt d b c)
    (hag : ∀ q, InRange b 32 q → d'.get? q = d.get? q) : CellAt d' b c := by
  obtain ⟨hw, hc⟩ := h
  refine ⟨bytesAt_agree hw (ag_base hag ?_), u32_ag hag hc (by omega)⟩
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- **A `Memory` is read from its 32 bytes, its pages' `Vec`'s buffer and its pages.** -/
theorem cellsAt_agree {a : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory} {pages : Nat → BitVec 64}
    {buf : BitVec 64} (h : CellsAt d a mem pages buf)
    (hag : ∀ q, InRange a 32 q ∨ InRange buf (8 * mem.pages.size) q ∨
      (∃ p < mem.pages.size, InRange (pages p) (32 * 2 ^ 16) q) → d'.get? q = d.get? q) :
    CellsAt d' a mem pages buf := by
  obtain ⟨hnw, h24, hv, hnwb, hp⟩ := h
  have ha : ∀ q, InRange a 32 q → d'.get? q = d.get? q := fun q hq => hag q (.inl hq)
  refine ⟨hnw, usize_ag ha h24 (by omega), vecAt_ag hv fun q hq => ha q (by unfold InRange at hq ⊢; omega), hnwb,
    fun p hp' => ?_⟩
  obtain ⟨hsz, hw, hne, hnwp, hc⟩ := hp p hp'
  refine ⟨hsz, usizeAt_agree hw fun i hi => hag _ (.inr (.inl (inR2 buf (by omega)))), hne, hnwp, fun i hi =>
    cellAt_agree (hc i hi) fun q hq => hag q (.inr (.inr ⟨p, hp', ?_⟩))⟩
  obtain ⟨t, ht, rfl⟩ := inRange_eq hq
  exact inR2 _ (by omega)

theorem keccakFlagsAt_agree {b : BitVec 64} {f : KeccakFlags} (h : KeccakFlagsAt d b f)
    (hag : ∀ q, InRange b 7 q → d'.get? q = d.get? q) : KeccakFlagsAt d' b f := by
  obtain ⟨h0, hp⟩ := h
  refine ⟨bytesAt_agree h0 (ag_base hag (by simp)), ?_⟩
  revert hp
  split <;> exact fun hp => bytes_ag hag hp (by simp)

theorem opAt_agree {b : BitVec 64} {op : ProverAsm.Model.Witness.Tables.Op} (h : OpAt d b op)
    (hag : ∀ q, InRange b 48 q → d'.get? q = d.get? q) : OpAt d' b op := by
  obtain ⟨hm, hnw, hop⟩ := h
  have b0 : ∀ {bs : List UInt8}, BytesAt d b bs → bs.length ≤ 48 → BytesAt d' b bs :=
    fun h hl => bytesAt_agree h (ag_base hag hl)
  refine ⟨fun i hi => by rw [hag _ (inR b hi)]; exact hm i hi, hnw, ?_⟩
  cases op with
  | xor x y z => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | mul x y z => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | set o k => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), bytes_ag hag hop.2.2 (by
      simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes])⟩
  | deref o1 o2 o3 mode => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | jump oc od of => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | keccak mm tail b8 cap out x flags =>
    obtain ⟨h0, hf, hm', ht, hb8, hc, ho, hx⟩ := hop
    exact ⟨b0 h0 (by simp), keccakFlagsAt_agree hf fun q hq => by
        obtain ⟨t, ht', rfl⟩ := inRange_eq hq
        exact hag _ (inR2 b (k := 1) (j := t) (by omega)),
      fun j => u32_ag hag (hm' j) (by omega), u32_ag hag ht (by omega), u32_ag hag hb8 (by omega),
      u32_ag hag hc (by omega), u32_ag hag ho (by omega), fun j => u32_ag hag (hx j) (by omega)⟩

end

end ProverAsm.Layout.X64.Build.S4
