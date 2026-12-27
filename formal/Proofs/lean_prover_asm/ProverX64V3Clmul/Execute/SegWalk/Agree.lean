module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# A segment's representation where memory agrees (x86-64)

`AgreeAt d d' a n`: the `n` bytes at `a` are the same in both memories. Each predicate of the representation holds of a memory that agrees
on the bytes it reads.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Segment SegMem Over Event Fixup)

@[expose] public section

/-- The `n` bytes from `a` are the same in `d'` as in `d`. -/
def AgreeAt (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

variable {d d' : DataMem}

theorem AgreeAt.sub {a : BitVec 64} {N o k : Nat} (h : AgreeAt d d' a N) (hk : o + k ≤ N) :
    AgreeAt d d' (a + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (o + i) (by omega)

theorem AgreeAt.sub0 {a : BitVec 64} {N k : Nat} (h : AgreeAt d d' a N) (hk : k ≤ N) :
    AgreeAt d d' a k := fun i hi ↦ h i (by omega)

theorem AgreeAt.of_inRange {a : BitVec 64} {n : Nat}
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) : AgreeAt d d' a n := fun i hi ↦
  h _ (by
    show (a + BitVec.ofNat 64 i - a).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi)

/-- A word at offset `o` of a range where memory agrees. -/
theorem wAgreeOff {a : BitVec 64} {N o n v : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) n v)
    (ha : AgreeAt d d' a N) (hk : o + n ≤ N) : WordAt d' (a + BitVec.ofNat 64 o) n v :=
  ProverAsm.Runtime.WordAt.of_agree h (ha.sub hk)

theorem BytesAt.agree {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (ha : AgreeAt d d' a bs.length) : BytesAt d' a bs := fun i hi ↦ by
  rw [ha i hi]; exact h i hi

/-- A word at `a + k#64`, `k` a literal. -/
theorem wAgreeLit {a : BitVec 64} {N n v : Nat} (k : Nat)
    (h : WordAt d (a + BitVec.ofNat 64 k) n v) (ha : AgreeAt d d' a N) (hk : k + n ≤ N) :
    WordAt d' (a + BitVec.ofNat 64 k) n v :=
  wAgreeOff h ha hk

/-- A word at `a`, the start of a range where memory agrees. -/
theorem wAgree0 {a : BitVec 64} {N n v : Nat} (h : WordAt d a n v)
    (ha : AgreeAt d d' a N) (hk : n ≤ N) : WordAt d' a n v :=
  ProverAsm.Runtime.WordAt.of_agree h (ha.sub0 hk)

/-! ## Cells, events, fixups, `Vec` headers -/

theorem CellAt.agree {a : BitVec 64} {c : Cell} (h : CellAt d a c) (ha : AgreeAt d d' a 32) :
    CellAt d' a c :=
  ⟨wAgree0 h.c0 ha (by decide), wAgreeLit 8 h.c1 ha (by decide), wAgreeLit 16 h.c2 ha (by decide),
    wAgreeLit 24 h.count ha (by decide), wAgreeLit 28 h.state ha (by decide)⟩

theorem EventAt.agree {a : BitVec 64} {e : Event} (h : EventAt d a e) (ha : AgreeAt d d' a 32) :
    EventAt d' a e := by
  cases e with
  | put c v =>
    obtain ⟨h0, h4, h8, h16, h24⟩ := h
    exact ⟨wAgree0 h0 ha (by decide), wAgreeLit 4 h4 ha (by decide), wAgreeLit 8 h8 ha (by decide),
      wAgreeLit 16 h16 ha (by decide), wAgreeLit 24 h24 ha (by decide)⟩
  | link a2 a3 =>
    obtain ⟨h0, h4, h8⟩ := h
    exact ⟨wAgree0 h0 ha (by decide), wAgreeLit 4 h4 ha (by decide), wAgreeLit 8 h8 ha (by decide)⟩
  | unwritten c =>
    obtain ⟨h0, h4⟩ := h
    exact ⟨wAgree0 h0 ha (by decide), wAgreeLit 4 h4 ha (by decide)⟩

theorem FixupAt.agree {a : BitVec 64} {f : Fixup} (h : FixupAt d a f) (ha : AgreeAt d d' a 12) :
    FixupAt d' a f :=
  ⟨wAgree0 h.row ha (by decide), wAgreeLit 4 h.cell ha (by decide), wAgreeLit 8 h.field ha (by decide),
    wAgreeLit 9 h.table ha (by decide), h.tableLt⟩

theorem VecHdrAt.agree {a : BitVec 64} {v : VecHdr} {len : Nat} (h : VecHdrAt d a v len)
    (ha : AgreeAt d d' a 24) : VecHdrAt d' a v len :=
  ⟨wAgree0 h.1 ha (by decide), wAgreeLit 8 h.2.1 ha (by decide), wAgreeLit 16 h.2.2.1 ha (by decide),
    h.2.2.2⟩

/-! ## Tables -/

/-- Full bucket `i` of a table, `t`'s control bytes: the `n` bytes at `f i` agree. -/
abbrev FullAgree {V : Type} (d d' : DataMem) (t : ProverAsm.Model.Segments.RawTable V)
    (f : Nat → BitVec 64) (n : Nat) : Prop :=
  ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → AgreeAt d d' (f i) n

/-- The links' `Vec<u32>`s' elements agree: each full bucket's `Vec` read at `d`. -/
abbrev VecsAgree (d d' : DataMem) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable (List Nat)) :
    Prop :=
  ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → ∀ hv : VecHdr,
    VecHdrAt d (linkBucket ctrl i + 8#64) hv (t.val i).length → AgreeAt d d' hv.ptr (4 * (t.val i).length)

theorem PendingAt.agree {ptr : BitVec 64} {p : Array (Nat × Nat)} (h : PendingAt d ptr p)
    (ha : AgreeAt d d' ptr (8 * p.size)) : PendingAt d' ptr p := fun i hi ↦
  ⟨wAgreeOff (o := 8 * i) (h i hi).1 ha (by omega), wAgreeOff (o := 8 * i + 4) (h i hi).2 ha (by omega)⟩

theorem LinkVecsIn.agree {x : SegTables} {lv : List Region} (h : LinkVecsIn d x lv)
    (hb : FullAgree d d' x.links (fun i ↦ linkBucket x.linkCtrl i + 8#64) 24) :
    LinkVecsIn d' x lv := by
  obtain ⟨lvh, hlv, hv⟩ := h
  exact ⟨lvh, hlv, fun i hi hf ↦ VecHdrAt.agree (hv i hi hf) (hb i hi hf)⟩

/-- Each full bucket's `Vec`: its header, its block among `lv`. -/
theorem LinkVecsIn.mem {x : SegTables} {lv : List Region} (h : LinkVecsIn d x lv) :
    ∀ i ≤ x.links.mask, (x.links.ctrl i).toNat < 0x80 → ∃ h : VecHdr,
      VecHdrAt d (linkBucket x.linkCtrl i + 8#64) h (x.links.val i).length ∧
        ∀ b ∈ h.block 4, b ∈ lv := by
  obtain ⟨lvh, rfl, hv⟩ := h
  exact fun i hi hf ↦ ⟨lvh i, hv i hi hf, fun b hb ↦ List.mem_flatMap.mpr
    ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hi), decide_eq_true hf⟩, hb⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk
