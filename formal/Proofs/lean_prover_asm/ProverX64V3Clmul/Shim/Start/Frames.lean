module

public import ProverX64V3Clmul.Shim.Start.Inv

/-!
# `start`'s values in other memory

The Rust values phases F and G carry from cut to cut, in memory that agrees with the old on the
bytes they read (`AgreeAt`): a call that writes none of them keeps them.

- `OpAt.frame`, `OpsVec.frame`: the instructions;
- `NamesAt.frame`, `NamesVec.frame`: the names (their bytes the input's);
- `RHintAt.frame`: a hint, its 40 bytes and its blocks (`rhintBlocks`);
- `VecBody.frame`: a `Vec`'s elements, its buffer.
-/

namespace ProverX64V3Clmul.Shim.Start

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
  ⟨h.1, VecBody.frame h.2 hag fun _ _ hae hop ↦ OpAt.frame hae hop⟩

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

/-- **An `isa::RHint`** in memory that agrees on its 40 bytes and its blocks (`rhintBlocks`). -/
theorem RHintAt.frame {e : BitVec 64} {h : RHint} (hag : AgreeAt d d' e 40)
    (hbl : ∀ b ∈ ProverAsm.Model.End.rhintBlocks d e, AgreeAt d d' b.1 b.2)
    (hr : RHintAt d e h) : RHintAt d' e h := by
  have e4 : ∀ o, o + 4 ≤ 40 → u32At d' e o = u32At d e o := fun o ho ↦ hag.u32 ho
  have e8 : ∀ o, o + 8 ≤ 40 → u64At d' e o = u64At d e o := fun o ho ↦ hag.u64 ho
  -- A `Vec` field at `16` (the sizes, a witness's name): its buffer is the hint's block.
  have hvec : ∀ {α : Type} {size : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α},
      ProverAsm.Model.End.rhintBlocks d e = vecBlock size (fieldOf d e 2) (fieldOf d e 3) →
      (∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr (u64At d e 24) size j) size →
        elem (elemAddr (u64At d e 24) size j) xs[j] →
        elem' (elemAddr (u64At d e 24) size j) xs[j]) →
      VecIn d e 16 size size elem xs → VecIn d' e 16 size size elem' xs := by
    intro α size elem elem' xs hblk helem hv
    refine VecIn.frame hv (hag.shift (by omega)) (fun h0 ↦ ?_) helem
    have hb := hbl (BitVec.ofNat 64 (fieldOf d e 3), size * fieldOf d e 2) (by
      rw [hblk]; simp [vecBlock, show fieldOf d e 2 ≠ 0 from h0])
    exact hb
  cases h with
  | allocArm ptr sel sizes =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 4 (fieldOf d e 2) (fieldOf d e 3) := by
      unfold ProverAsm.Model.End.rhintBlocks; rw [← u32_zero, h0]; rfl
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec htag (fun j _ hae hs ↦ (hae.u32 (by omega)).trans hs) hv⟩
  | witnessStack name base len =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 2) (fieldOf d e 3) := by
      unfold ProverAsm.Model.End.rhintBlocks; rw [← u32_zero, h0]; rfl
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec htag (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | witnessHeap name ptr lo len =>
    obtain ⟨h0, h1, h2, h3, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 2) (fieldOf d e 3) := by
      unfold ProverAsm.Model.End.rhintBlocks; rw [← u32_zero, h0]; rfl
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3,
      hvec htag (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | print cell =>
    obtain ⟨h0, h1, hm8, hle, hlt, hnz, hm⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 1) (fieldOf d e 2) := by
      unfold ProverAsm.Model.End.rhintBlocks; rw [← u32_zero, h0]; rfl
    rw [← e8 24 (by omega), ← e8 8 (by omega)] at hle
    rw [← e8 8 (by omega)] at hlt
    rw [← e8 16 (by omega)] at hnz
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (hag.shift (by omega)).mapped hm8,
      hle, hlt, hnz, ?_⟩
    rw [e8 16 (by omega), e8 24 (by omega)]
    by_cases hc : u64At d e 8 = 0
    · have : u64At d e 24 = 0 := by rw [e8 24 (by omega), e8 8 (by omega)] at hle; omega
      rw [this]; intro i hi; omega
    · have hb := hbl (BitVec.ofNat 64 (fieldOf d e 2), 1 * fieldOf d e 1) (by
        rw [htag]; simp [vecBlock, show fieldOf d e 1 ≠ 0 from hc])
      have hle' : u64At d e 24 ≤ u64At d e 8 := by rw [e8 24 (by omega), e8 8 (by omega)] at hle; exact hle
      exact (hb.mono (show u64At d e 24 ≤ 1 * fieldOf d e 1 by
        rw [Nat.one_mul]; exact hle')).mapped hm
  | log2Ceil bits dst nbits floor =>
    obtain ⟨h0, h1, h2, h3, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, DestAt.frame ((hag.mono (by omega))) hd⟩
  | bitDecompose value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | bitDecomposeExp value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd, ho⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.frame (hag.mono (by omega)) hd, OptAt.frame (hag.mono (by omega)) ho⟩
  | windowsExp value dest pos start width count =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | allocFrames ptr size stop si tail =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e8 24 (by omega)).trans h5⟩
  | _ =>
    simp (disch := omega) only [RHintAt, e4] at hr ⊢
    exact hr

/-! ## The hint map -/

open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

theorem AgreeAt.wordAt {a : BitVec 64} {n o v : Nat} (h : AgreeAt d d' a n) (ho : o + 8 ≤ n)
    (hw : WordAt d (a + BitVec.ofNat 64 o) 8 v) : WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
  ⟨(h.shift ho).mapped hw.1, (h.wordOf ho).trans hw.2⟩

/-- A field `k + 1` of a value is field `k` of the value `8` bytes on. -/
theorem fieldOf_succ (d : DataMem) (b : BitVec 64) (k : Nat) :
    fieldOf d (b + 8#64) k = fieldOf d b (k + 1) := by
  unfold fieldOf
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr2, show 8 + 8 * k = 8 * (k + 1) by omega]

/-- **The hint map** in memory that agrees on its 48 bytes, its blocks (`ProverAsm.Model.End.hintsBlocks`), and for the
empty singleton the static group its control bytes point to. -/
theorem MapHolds.frame {c : SC} {a : BitVec 64} {byPc : List (Nat × List RHint)}
    (h : MapHolds c d a byPc) (hhdr : AgreeAt d d' a 48)
    (hstat : fieldOf d a 1 = 0 → AgreeAt d d' (BitVec.ofNat 64 (fieldOf d a 0)) 16)
    (hbl : Agree d d' (ProverAsm.Model.End.hintsBlocks d a)) :
    MapHolds c d' a byPc ∧ ProverAsm.Model.End.hintsBlocks d' a = ProverAsm.Model.End.hintsBlocks d a := by
  obtain ⟨ctrl, t, mp, hraw, hrep, hok, hitems, hnd, hlt, hfull⟩ := h
  have hf : ∀ k, 8 * k + 8 ≤ 48 → fieldOf d' a k = fieldOf d a k := fun k hk ↦ hhdr.field hk
  obtain ⟨hbeq, hok'⟩ := hints_congr hbl (fun _ hx ↦ hx) (fun k hk ↦ hf k (by omega)) hok
  refine ⟨⟨ctrl, t, mp, ?_, by rw [hf 4 (by omega), hf 5 (by omega)]; exact hrep, hok', hitems, hnd,
    hlt, ?_⟩, hbeq⟩
  all_goals
    have hc0 : fieldOf d a 0 = ctrl.toNat := by
      have := hraw.ptr.2; rw [← this]; unfold fieldOf; simp
    have hc1 : fieldOf d a 1 = t.mask := hraw.mask.2
    have hc3 : fieldOf d a 3 = t.items := hraw.items.2
    have hctrl : BitVec.ofNat 64 (fieldOf d a 0) = ctrl := by rw [hc0]; simp
  -- A full bucket's table is not the empty singleton.
  all_goals
    have hne : ∀ i ≤ t.mask, t.Full i → t.mask ≠ 0 := fun i hi hfi hm ↦ by
      have := (hrep.empty hm).2.2 i (by omega)
      unfold RawTable.Full at hfi
      rw [this] at hfi
      exact absurd hfi (by decide)
  -- The table's block, when the table is not the empty singleton.
  all_goals
    have hT : t.mask ≠ 0 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)))
        (33 * (t.mask + 1) + 16) := fun hm ↦ by
      have hmem : (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16) ∈
          ProverAsm.Model.End.hintsBlocks d a := by
        unfold ProverAsm.Model.End.hintsBlocks
        rw [hc1, hctrl]
        simp only [hm, ↓reduceIte]
        exact List.mem_append_right _ List.mem_cons_self
      exact fun j hj ↦ hbl _ hmem j hj
  · have hp0 := hhdr.wordAt (o := 0) (by omega) (by simpa using hraw.ptr)
    simp only [BitVec.add_zero] at hp0
    refine ⟨hp0, hhdr.wordAt (by omega) hraw.mask,
      hhdr.wordAt (by omega) hraw.growth, hhdr.wordAt (by omega) hraw.items, hraw.align,
      fun j hj ↦ ?_, fun i hi hfi ↦ ?_⟩
    · by_cases hm : t.mask = 0
      · have hs := hstat (hc1.trans hm)
        rw [hctrl] at hs
        unfold ProverAsm.Runtime.HashTable.ctrlLen at hj
        rw [hs j (by omega)]
        exact hraw.ctrlBytes j hj
      · unfold ProverAsm.Runtime.HashTable.ctrlLen at hj
        rw [ctrl_addr ctrl t.mask j, hT hm _ (by omega), ← ctrl_addr]
        exact hraw.ctrlBytes j hj
    · have hm := hne i hi hfi
      have hb : AgreeAt d d' (ProverAsm.Runtime.HashTable.bucketAt ctrl 32 i) 32 := by
        unfold ProverAsm.Runtime.HashTable.bucketAt
        rw [bucket_addr ctrl hi]
        exact (hT hm).shift (by
          have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
          omega)
      obtain ⟨h0, h1, h2, h3⟩ := hraw.elems i hi hfi
      refine ⟨(hb.u32 (by omega)).trans h0, ?_, ?_, ?_⟩
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h1
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h2
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h3
  · intro i hi hfi
    obtain ⟨e, he, hk, hl, hv⟩ := hfull i hi hfi
    refine ⟨e, he, hk, hl, ?_⟩
    have hm := hne i hi hfi
    obtain ⟨-, h1, h2, h3⟩ := hraw.elems i hi hfi
    -- The bucket is one of the drop's full buckets, its blocks the map's.
    have hmem : i ∈ fullBuckets d ctrl t.mask t.items := by
      have hcnt := (hok (hc1 ▸ hm)).2.2.1
      rw [hc1, hctrl, hc3] at hcnt
      unfold fullBuckets
      rw [List.take_of_length_le (by omega)]
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
      unfold bucketFull
      rw [hraw.ctrlBytes i (by unfold ProverAsm.Runtime.HashTable.ctrlLen; omega)]
      exact decide_eq_true hfi
    have hsubB : ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) ⊆ ProverAsm.Model.End.hintsBlocks d a := by
      intro x hx
      unfold ProverAsm.Model.End.hintsBlocks
      rw [hc1, hctrl, hc3]
      simp only [hm, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hmem, hx⟩)
    have hbk : ∀ k, fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) (k + 1) =
        fieldOf d (ProverAsm.Runtime.HashTable.bucketAt ctrl 32 i + 8#64) k := fun k ↦ by
      rw [fieldOf_succ]; rfl
    refine VecBody.frame hv (fun hc ↦ ?_) fun j hj hae hr ↦ RHintAt.frame hae (fun b hb ↦ ?_) hr
    · have hmem : (BitVec.ofNat 64 (t.val i).2.1, 40 * (t.val i).1) ∈
          ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) := by
        unfold ProverAsm.Model.End.bucketBlocks
        refine List.mem_append_right _ ?_
        rw [hbk 0, hbk 1, h1, h2]
        simp [vecBlock, hc]
      exact fun j hj ↦ hbl _ (hsubB hmem) j hj
    · have hmem : b ∈ ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) := by
        unfold ProverAsm.Model.End.bucketBlocks
        refine List.mem_append_left _ ?_
        rw [hbk 1, hbk 2, h2, h3]
        exact mem_arrayBlocks (by rw [hl]; exact hj) hb
      exact fun j hj ↦ hbl _ (hsubB hmem) j hj

end

end

end ProverX64V3Clmul.Shim.Start
