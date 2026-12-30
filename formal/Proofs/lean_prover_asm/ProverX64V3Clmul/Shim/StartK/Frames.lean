module

public import ProverX64V3Clmul.Shim.StartK.Inv

/-!
# `start`'s values in other memory

The Rust values phases F and G carry from cut to cut, in memory that agrees with the old on the
bytes they read (`AgreeAt`): a call that writes none of them keeps them.

- `OpAt.frame`, `OpsVec.frame`: the instructions;
- `NamesAt.frame`, `NamesVec.frame`: the names (their bytes the input's);
- `VecBody.frame`, `VecIn.frame`: a `Vec`'s elements, its buffer.

A hint and the hint map: `Shim/StartK/HintFrames.lean`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
set_option linter.unusedSectionVars false

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Model.End.Repr ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At)

@[expose] public section

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
def AgreeAt (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

section
variable {d d' : DataMem}

theorem addr2 (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem AgreeAt.shift {a : BitVec 64} {n o m : Nat} (h : AgreeAt d d' a n) (hm : o + m ≤ n) :
    AgreeAt d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [addr2]; exact h _ (by omega)

theorem AgreeAt.mono {a : BitVec 64} {n m : Nat} (h : AgreeAt d d' a n) (hm : m ≤ n) :
    AgreeAt d d' a m := fun i hi ↦ h i (by omega)

theorem AgreeAt.wordOf {a : BitVec 64} {n o w : Nat} (h : AgreeAt d d' a n) (ho : o + w ≤ n) :
    ProverAsm.Runtime.wordOf d' (a + BitVec.ofNat 64 o) w =
      ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) w :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ by rw [addr2]; exact h _ (by omega)

theorem AgreeAt.byteAt {a : BitVec 64} {n o : Nat} (h : AgreeAt d d' a n) (ho : o < n) :
    byteAt d' a o = byteAt d a o := by
  unfold DecodeOp.byteAt; rw [h o ho]

theorem AgreeAt.u32 {a : BitVec 64} {n o : Nat} (h : AgreeAt d d' a n) (ho : o + 4 ≤ n) :
    u32At d' a o = u32At d a o := h.wordOf ho

theorem AgreeAt.u64 {a : BitVec 64} {n o : Nat} (h : AgreeAt d d' a n) (ho : o + 8 ≤ n) :
    u64At d' a o = u64At d a o := h.wordOf ho

theorem AgreeAt.field {a : BitVec 64} {n k : Nat} (h : AgreeAt d d' a n) (hk : 8 * k + 8 ≤ n) :
    fieldOf d' a k = fieldOf d a k := h.wordOf hk

theorem AgreeAt.mapped {a : BitVec 64} {n : Nat} (h : AgreeAt d d' a n) (hm : Mapped d a n) :
    Mapped d' a n := fun i hi ↦ by rw [h i hi]; exact hm i hi

theorem AgreeAt.bytes {a : BitVec 64} {bs : List UInt8} (h : AgreeAt d d' a bs.length)
    (hb : BytesAt d a bs) : BytesAt d' a bs := fun i hi ↦ by rw [h i hi]; exact hb i hi

/-- An element of a buffer the memories agree on. -/
theorem AgreeAt.elem {ptr size cap j : Nat} (h : AgreeAt d d' (BitVec.ofNat 64 ptr) (size * cap))
    (hj : j < cap) : AgreeAt d d' (elemAddr ptr size j) size := fun t ht ↦ by
  have := Nat.mul_le_mul_left size (show j + 1 ≤ cap by omega)
  rw [Nat.mul_succ] at this
  unfold elemAddr
  rw [addr2]
  exact h _ (by omega)

/-- **A `Vec`'s elements in memory that agrees on its buffer.** -/
theorem VecBody.frame {α : Type} {size align cap ptr : Nat} {elem elem' : BitVec 64 → α → Prop}
    {xs : List α} (h : VecBody d size align elem cap ptr xs)
    (hag : cap ≠ 0 → AgreeAt d d' (BitVec.ofNat 64 ptr) (size * cap))
    (helem : ∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr ptr size j) size →
      elem (elemAddr ptr size j) xs[j] → elem' (elemAddr ptr size j) xs[j]) :
    VecBody d' size align elem' cap ptr xs := by
  obtain ⟨hlen, hcap, hp, hal, hel⟩ := h
  refine ⟨hlen, hcap, hp, hal, fun j hj ↦ ?_⟩
  have hae := (hag (by omega)).elem (show j < cap by omega)
  exact ⟨hae.mapped (hel j hj).1, helem j hj hae (hel j hj).2⟩

/-! ## The instructions -/

/-- **An `isa::Op`** in memory that agrees on its 48 bytes. -/
theorem OpAt.frame {a : BitVec 64} {op : Op} (h : AgreeAt d d' a 48)
    (hop : DecodeOp.OpAt d a op) : DecodeOp.OpAt d' a op := by
  have e1 : ∀ o, o < 48 → byteAt d' a o = byteAt d a o := fun o ho ↦ h.byteAt ho
  have e4 : ∀ o, o + 4 ≤ 48 → u32At d' a o = u32At d a o := fun o ho ↦ h.u32 ho
  have e8 : ∀ o, o + 8 ≤ 48 → u64At d' a o = u64At d a o := fun o ho ↦ h.u64 ho
  cases op <;>
    simp (disch := omega) only [DecodeOp.OpAt, DecodeOp.Offs3, e1, e4, e8] at hop ⊢ <;>
    exact hop

/-- **The instructions' `Vec`** in memory that agrees on its buffer. -/
theorem OpsVec.frame {g : Nat → BitVec 64} {prog : List Op} (h : OpsVec d g prog)
    (hag : (g 33).toNat ≠ 0 → AgreeAt d d' (BitVec.ofNat 64 (g 34).toNat) (48 * (g 33).toNat)) :
    OpsVec d' g prog :=
  ⟨h.1, VecBody.frame h.2.1 hag fun _ _ hae hop ↦ OpAt.frame hae hop, h.2.2⟩

/-! ## The names -/

/-- **The names' `&[&str]`** in memory that agrees on the slice's `16 · len` bytes and on the
names' bytes. -/
theorem NamesAt.frame {p : BitVec 64} {names : List String} (h : NamesAt d p names)
    (hag : AgreeAt d d' p (16 * names.length))
    (hb : ∀ j (hj : j < names.length), ∀ i < names[j].toUTF8.toList.length,
      d'.get? (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0) + BitVec.ofNat 64 i) =
        d.get? (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0) + BitVec.ofNat 64 i)) :
    NamesAt d' p names := by
  intro j hj
  have hs : AgreeAt d d' (p + BitVec.ofNat 64 (16 * j)) 16 := hag.shift (by omega)
  have h0 : fieldOf d' (p + BitVec.ofNat 64 (16 * j)) 0 = fieldOf d (p + BitVec.ofNat 64 (16 * j)) 0 :=
    hs.field (by omega)
  have h1 : fieldOf d' (p + BitVec.ofNat 64 (16 * j)) 1 = fieldOf d (p + BitVec.ofNat 64 (16 * j)) 1 :=
    hs.field (by omega)
  obtain ⟨hl, hbs, hnw⟩ := h j hj
  refine ⟨h1.trans hl, ?_, ?_⟩
  · rw [h0]
    intro i hi
    rw [hb j hj i hi]
    exact hbs i hi
  · rw [h0]; exact hnw

/-! ## A hint -/

theorem DestAt.frame {a : BitVec 64} {o : Nat} {x : LeanVM.Prover.Exec.BitsDest}
    (h : AgreeAt d d' a (o + 8)) (hx : DestAt d a o x) : DestAt d' a o x := by
  cases x <;> simp only [DestAt] at hx ⊢ <;> rw [h.u32 (by omega), h.u32 (by omega)] <;> exact hx

theorem OptAt.frame {a : BitVec 64} {o : Nat} {x : Option Nat} (h : AgreeAt d d' a (o + 8))
    (hx : OptAt d a o x) : OptAt d' a o x := by
  cases x <;> simp only [OptAt] at hx ⊢
  · rw [h.u32 (by omega)]; exact hx
  · rw [h.u32 (by omega), h.u32 (by omega)]; exact hx

/-- **A `Vec` at `a + o`** in memory that agrees on its header and its buffer. -/
theorem VecIn.frame {α : Type} {a : BitVec 64} {o size align : Nat}
    {elem elem' : BitVec 64 → α → Prop} {xs : List α} (h : VecIn d a o size align elem xs)
    (hh : AgreeAt d d' (a + BitVec.ofNat 64 o) 24)
    (hag : u64At d a o ≠ 0 →
      AgreeAt d d' (BitVec.ofNat 64 (u64At d a (o + 8))) (size * u64At d a o))
    (helem : ∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr (u64At d a (o + 8)) size j) size →
      elem (elemAddr (u64At d a (o + 8)) size j) xs[j] →
      elem' (elemAddr (u64At d a (o + 8)) size j) xs[j]) :
    VecIn d' a o size align elem' xs := by
  have e : ∀ k, 8 * k + 8 ≤ 24 → u64At d' a (o + 8 * k) = u64At d a (o + 8 * k) := fun k hk ↦ by
    unfold DecodeOp.u64At
    rw [← addr2]
    exact hh.wordOf (o := 8 * k) hk
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1 e2
  obtain ⟨hm, hl, hb⟩ := h
  refine ⟨hh.mapped hm, by rw [show o + 16 = o + 8 * 2 from rfl, e2]; exact hl, ?_⟩
  rw [e0, e1]
  exact VecBody.frame hb hag helem

theorem u32_zero {a : BitVec 64} : u32At d a 0 = ProverAsm.Runtime.wordOf d a 4 := by
  unfold DecodeOp.u32At; rw [BitVec.add_zero]

end

end

end ProverX64V3Clmul.Shim.StartK
