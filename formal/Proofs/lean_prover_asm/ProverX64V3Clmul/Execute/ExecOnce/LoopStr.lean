module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the streams' state in the parts' loop

`Plan::new`'s loop grows three buffers: `streams` (40 bytes a stream), `pops` (a word a stream) and `stream_of` (24
bytes an entry, `strFoldHash`). A new name changes all three (612 to 744).

- `StrHdr`, `StrHdr.blocks`, `StrG`: the buffers, their blocks, and the ghosts 56 to 65;
- `StrOk`: what holds of them whatever the memory: the names and pops of `n` streams, the map from a name to its stream;
- `StrM`: the memory fact: `M0`, what the loop keeps besides, and the buffers' bytes;
- `strAt_held`, `StrA.heldM`: it reads only the function's blocks and areas of the entry;
- `StrA`: both, with the blocks distinct;
- `StrA.tab`, `.ent`, `.hit`: what the lookup asks (`TabIn`, `TabEnt`, `HitH`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash NoDeleted)

@[expose] public section

/-- **A `&str` at `a`** in `d`: the name `s`, its bytes at `q`. -/
def StrRefP (d : DataMem) (a q : BitVec 64) (s : String) : Prop :=
  WordAt d a 8 q.toNat ∧ WordAt d (a + BitVec.ofNat 64 8) 8 s.utf8ByteSize ∧ BytesAt d q s.toUTF8.toList

/-- The name `s`'s bytes at `q` are an area of the entry, in the program. -/
def NameOk (c : Call) (q : BitVec 64) (s : String) : Prop :=
  NoWrap q s.utf8ByteSize ∧ s.utf8ByteSize < 2 ^ 63 ∧ (0 < s.utf8ByteSize → c.fr.Area q s.utf8ByteSize) ∧
    ∀ i < s.utf8ByteSize, ProgIn c (q + BitVec.ofNat 64 i)

/-- **The buffers**: `streams`, `pops`, and `stream_of`'s control bytes, table and the addresses of its keys' bytes, by
bucket. -/
structure StrHdr where
  s : VecHdr
  p : VecHdr
  ctrl : BitVec 64
  t : HashTable.RawTable String Nat
  kq : Nat → BitVec 64

/-- The buffers' blocks: at most one each. -/
def StrHdr.blocks (h : StrHdr) : List Region :=
  h.s.block 40 ++ (h.p.block 8 ++ HashTable.block 24 h.ctrl h.t.mask)

/-- **The ghosts 56 to 65**, with `n` streams. -/
structure StrG (h : StrHdr) (n : Nat) (g : Nat → BitVec 64) : Prop where
  g56 : g 56 = h.s.cap
  g57 : g 57 = h.s.ptr
  g58 : g 58 = BitVec.ofNat 64 n
  g59 : g 59 = h.p.cap
  g60 : g 60 = h.p.ptr
  g61 : g 61 = BitVec.ofNat 64 n
  g62 : g 62 = h.ctrl
  g63 : g 63 = BitVec.ofNat 64 h.t.mask
  g64 : g 64 = BitVec.ofNat 64 h.t.growth
  g65 : g 65 = BitVec.ofNat 64 h.t.items

/-- A stream: its name, its entries' pointer (null for none) and count. -/
abbrev StrE : Type := String × BitVec 64 × Nat

/-- **What holds whatever the memory**: as many pops as streams, room for them, buffers below `2 ^ 63` bytes, and the
map from a name to its stream. -/
structure StrOk [Kraken.Labels] (c : Call) (h : StrHdr) (ss : List StrE) (ps : List Nat)
    (tm : String → Option Nat) : Prop where
  len : ps.length = ss.length
  sLe : ss.length ≤ h.s.cap.toNat
  pLe : ss.length ≤ h.p.cap.toNat
  sLt : 40 * h.s.cap.toNat < 2 ^ 63
  pLt : 8 * h.p.cap.toNat < 2 ^ 63
  lt32 : ss.length < 2 ^ 32
  rep : h.t.Rep strFoldHash tm
  noDel : NoDeleted h.t
  map : ∀ s w, tm s = some w ↔ ∃ hi : w < ss.length, ss[w].1 = s
  al : h.ctrl.toNat % 16 = 0
  stat : h.t.mask = 0 → c.fr.Area h.ctrl 16 ∧ Apart h.ctrl 16 (addrOf ".LCPI273_0") 16
  key : ∀ i ≤ h.t.mask, h.t.Full i → NameOk c (h.kq i) (h.t.key i)

/-- **`streams`' bytes** at `x`: a stream is its name, its entries' pointer and count, and position 0. -/
def StrsAt (c : Call) (d : DataMem) (x : BitVec 64) (ss : List StrE) : Prop :=
  ∀ i (hi : i < ss.length), (∃ q, StrRefP d (x + BitVec.ofNat 64 (40 * i)) q ss[i].1 ∧ NameOk c q ss[i].1) ∧
    WordAt d (x + BitVec.ofNat 64 (40 * i + 16)) 8 ss[i].2.1.toNat ∧
    (ss[i].2.1 ≠ 0 → WordAt d (x + BitVec.ofNat 64 (40 * i + 24)) 8 ss[i].2.2) ∧
    WordAt d (x + BitVec.ofNat 64 (40 * i + 32)) 8 0

/-- **`pops`' bytes** at `x`: a word each. -/
def PopsAt (d : DataMem) (x : BitVec 64) (ps : List Nat) : Prop :=
  ∀ i (hi : i < ps.length), WordAt d (x + BitVec.ofNat 64 (8 * i)) 8 ps[i]

/-- **`stream_of`'s bytes**: its control bytes and its entries, their keys' bytes at `kq`. -/
structure TabAt (d : DataMem) (ctrl : BitVec 64) (t : HashTable.RawTable String Nat) (kq : Nat → BitVec 64) : Prop where
  bytes : ∀ j < HashTable.ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  ent : ∀ i ≤ t.mask, t.Full i → StrRefP d (HashTable.bucketAt ctrl 24 i) (kq i) (t.key i) ∧
    WordAt d (HashTable.bucketAt ctrl 24 i + BitVec.ofNat 64 16) 4 (t.val i)

/-- **The buffers' bytes** in `d`. -/
structure StrAt (c : Call) (d : DataMem) (h : StrHdr) (ss : List StrE) (ps : List Nat) : Prop where
  str : StrsAt c d h.s.ptr ss
  pop : PopsAt d h.p.ptr ps
  tab : TabAt d h.ctrl h.t h.kq

/-- **The loop's memory fact**: `M0` and the buffers' bytes. -/
def StrM (c : Call) (M0 : DataMem → Prop) (h : StrHdr) (ss : List StrE) (ps : List Nat) (d : DataMem) : Prop :=
  M0 d ∧ StrAt c d h ss ps

/-- **The streams' state** beside the blocks `bl0` and the fact `M0`: the blocks are distinct. -/
structure StrA [Kraken.Labels] (c : Call) (bl0 : List Region) (M0 : DataMem → Prop) (h : StrHdr) (ss : List StrE)
    (ps : List Nat) (tm : String → Option Nat) : Prop where
  ok : StrOk c h ss ps tm
  nd : (h.blocks ++ bl0).Nodup
  held : HeldM c bl0 M0

end

public section

variable {c : Call} {bl bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE} {ps : List Nat}
  {tm : String → Option Nat} {d d' : DataMem}

/-- A word whose bytes are kept. -/
theorem word_same {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v)
    (hs : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [hs i hi]; exact hw.1 i hi, (ProverAsm.Runtime.wordOf_congr hs).trans hw.2⟩

/-- `n` bytes at offset `o` of a block of the function's are held. -/
theorem held_blk {X : Region} (hX : X ∈ bl) {o n : Nat} (hle : o + n ≤ X.2) :
    ∀ i < n, Held c bl (X.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
  .inl ⟨X, hX, by rw [addr_add]; exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)⟩

theorem held_area {b : BitVec 64} {n : Nat} (hb : c.fr.Area b n) : ∀ i < n, Held c bl (b + BitVec.ofNat 64 i) :=
  fun _ hi ↦ .inr ⟨b, n, hb, ProverX64V3Clmul.Hints.inRange_off0 hi⟩

/-- **A name kept**, its 16 bytes and the areas of the entry being kept. -/
theorem StrRefP.same {a a' q : BitVec 64} {s : String} (h : StrRefP d a q s) (hO : NameOk c q s)
    (h16 : ∀ i < 16, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (ha : ∀ b n, c.fr.Area b n → ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    StrRefP d' a' q s := by
  obtain ⟨w0, w8, hb⟩ := h
  have e : ∀ o n v, o + n ≤ 16 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a' + BitVec.ofNat 64 o) n v :=
    fun o n v ho hw ↦ by
      have hs : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
          d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [addr_add, addr_add]
        exact h16 _ (by omega)
      refine ⟨fun i hi ↦ by rw [hs i hi]; exact hw.1 i hi, Eq.trans ?_ hw.2⟩
      unfold wordOf
      exact congrArg _ (List.map_congr_left fun i hi ↦ by rw [hs i (List.mem_range.mp hi)])
  have w0' := e 0 8 _ (by decide) (by rwa [BitVec.add_zero])
  rw [BitVec.add_zero] at w0'
  refine ⟨w0', e 8 8 _ (by decide) w8, fun i hi ↦ ?_⟩
  have hi' : i < s.utf8ByteSize := by rwa [utf8_len] at hi
  rw [ha q _ (hO.2.2.1 (by omega)) i hi']
  exact hb i hi

/-- A buffer with elements has a block. -/
theorem vec_block {x : VecHdr} {size n : Nat} (hn : 0 < n) (hle : n ≤ x.cap.toNat) :
    x.block size = [(x.ptr, size * x.cap.toNat)] := by
  unfold VecHdr.block
  rw [ite_eq_right]
  intro h0
  rw [h0] at hle
  exact absurd hle (by simp; omega)

theorem mem_s {X : Region} (hX : X ∈ h.s.block 40) : X ∈ h.blocks ++ bl0 :=
  List.mem_append_left _ (List.mem_append_left _ hX)

theorem mem_p {X : Region} (hX : X ∈ h.p.block 8) : X ∈ h.blocks ++ bl0 :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hX))

theorem mem_t {X : Region} (hX : X ∈ HashTable.block 24 h.ctrl h.t.mask) : X ∈ h.blocks ++ bl0 :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hX))

/-- The table's block, when it has one. -/
theorem tab_block {ctrl : BitVec 64} {m : Nat} (h0 : m ≠ 0) :
    (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (m + 1)), HashTable.ctrlOff 24 (m + 1) + m + 1 + 16) ∈
      HashTable.block 24 ctrl m := by
  unfold HashTable.block
  rw [ite_eq_right h0]
  exact List.mem_singleton_self _

/-- What the entry's areas keep. -/
theorem areas_kept (hs : ∀ a, Held c bl a → d'.get? a = d.get? a) :
    ∀ b n, c.fr.Area b n → ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i) :=
  fun _ _ hb i hi ↦ hs _ (held_area hb i hi)

/-- `streams`' facts read its block and areas of the entry. -/
theorem strs_held {x : VecHdr} (hle : ss.length ≤ x.cap.toNat) :
    HeldM c (x.block 40) fun d ↦ StrsAt c d x.ptr ss := fun d d' hs hA i hi ↦ by
  have hb : ∀ o n, o + n ≤ 40 → ∀ j < n,
      Held c (x.block 40) (x.ptr + BitVec.ofNat 64 (40 * i + o) + BitVec.ofNat 64 j) :=
    fun o n ho ↦ held_blk (X := (x.ptr, 40 * x.cap.toNat)) (o := 40 * i + o) (n := n)
      (by rw [vec_block (n := ss.length) (by omega) hle]; exact List.mem_singleton_self _)
      (by show _ ≤ 40 * x.cap.toNat; omega)
  obtain ⟨⟨q, h1, hq⟩, h2, h3, h4⟩ := hA i hi
  exact ⟨⟨q, h1.same hq (fun j hj ↦ hs _ (hb 0 16 (by decide) j hj)) (areas_kept hs), hq⟩,
    word_same h2 fun j hj ↦ hs _ (hb 16 8 (by decide) j hj),
    fun h0 ↦ word_same (h3 h0) fun j hj ↦ hs _ (hb 24 8 (by decide) j hj),
    word_same h4 fun j hj ↦ hs _ (hb 32 8 (by decide) j hj)⟩

/-- `pops`' facts read its block. -/
theorem pops_held {x : VecHdr} (hle : ps.length ≤ x.cap.toNat) :
    HeldM c (x.block 8) fun d ↦ PopsAt d x.ptr ps := fun d d' hs hA i hi ↦
  word_same (hA i hi) fun j hj ↦ hs _ (held_blk (X := (x.ptr, 8 * x.cap.toNat)) (o := 8 * i) (n := 8)
    (by rw [vec_block (n := ps.length) (by omega) hle]; exact List.mem_singleton_self _)
    (by show _ ≤ 8 * x.cap.toNat; omega) j hj)

/-- A full bucket is one of a table with a block. -/
theorem full_mask {t : HashTable.RawTable String Nat} (hr : t.Rep strFoldHash tm) {i : Nat} (hi : i ≤ t.mask)
    (hf : t.Full i) : t.mask ≠ 0 := fun h0 ↦ by
  have := (hr.empty h0).2.2 i (by omega)
  unfold HashTable.RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- Bucket `i` in the table's block. -/
theorem bkt_held {ctrl : BitVec 64} {m i o n : Nat} (h0 : m ≠ 0) (hi : i ≤ m) (ho : o + n ≤ 24) :
    ∀ j < n, Held c (HashTable.block 24 ctrl m)
      (HashTable.bucketAt ctrl 24 i + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hoff : 24 * (m + 1) ≤ HashTable.ctrlOff 24 (m + 1) := by
    unfold HashTable.ctrlOff
    omega
  have hblk := tab_block (ctrl := ctrl) h0
  generalize HashTable.ctrlOff 24 (m + 1) = C at hoff hblk
  have e : HashTable.bucketAt ctrl 24 i = ctrl - BitVec.ofNat 64 C + BitVec.ofNat 64 (C - 24 * (i + 1)) := by
    unfold HashTable.bucketAt
    have h1 : BitVec.ofNat 64 C = BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 (C - 24 * (i + 1)) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
    rw [h1]
    exact (sub_add_part _ _ _).symm
  intro j hj
  rw [e, addr_add _ (C - 24 * (i + 1)) o]
  exact held_blk (X := (ctrl - BitVec.ofNat 64 C, C + m + 1 + 16)) (o := C - 24 * (i + 1) + o) (n := n) hblk
    (by show _ ≤ C + m + 1 + 16; omega) j hj

/-- **`stream_of`'s facts read its block and areas of the entry.** -/
theorem tab_held {ctrl : BitVec 64} {t : HashTable.RawTable String Nat} {kq : Nat → BitVec 64}
    (hr : t.Rep strFoldHash tm) (hst : t.mask = 0 → c.fr.Area ctrl 16)
    (hk : ∀ i ≤ t.mask, t.Full i → NameOk c (kq i) (t.key i)) :
    HeldM c (HashTable.block 24 ctrl t.mask) fun d ↦ TabAt d ctrl t kq := fun d d' hs hA ↦ by
  refine ⟨fun j hj ↦ (hs _ ?_).trans (hA.bytes j hj), fun i hi hf ↦ ?_⟩
  · unfold HashTable.ctrlLen at hj
    by_cases h0 : t.mask = 0
    · exact held_area (hst h0) j (by omega)
    · have hblk := tab_block (ctrl := ctrl) h0
      generalize HashTable.ctrlOff 24 (t.mask + 1) = C at hblk
      have := held_blk (c := c) (X := (ctrl - BitVec.ofNat 64 C, C + t.mask + 1 + 16)) hblk (o := C + j) (n := 1)
        (by show _ ≤ C + t.mask + 1 + 16; omega) 0 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← addr_add, BitVec.sub_add_cancel] at this
  · obtain ⟨h1, h2⟩ := hA.ent i hi hf
    have h0 := full_mask hr hi hf
    refine ⟨h1.same (hk i hi hf) (fun j hj ↦ hs _ ?_) (areas_kept hs),
      word_same h2 fun j hj ↦ hs _ (bkt_held h0 hi (by decide) j hj)⟩
    have := bkt_held (c := c) (ctrl := ctrl) (o := 0) (n := 16) h0 hi (by decide) j hj
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

section
variable [Kraken.Labels]

/-- **The buffers' facts read only the function's blocks and areas of the entry.** -/
theorem strAt_held (hO : StrOk c h ss ps tm) : HeldM c (h.blocks ++ bl0) fun d ↦ StrAt c d h ss ps :=
  fun d d' hs hA ↦
    ⟨(strs_held hO.sLe).mono (fun _ ↦ mem_s) d d' hs hA.str,
      (pops_held (hO.len ▸ hO.pLe)).mono (fun _ ↦ mem_p) d d' hs hA.pop,
      (tab_held hO.rep (fun h0 ↦ (hO.stat h0).1) hO.key).mono (fun _ ↦ mem_t) d d' hs hA.tab⟩

theorem StrA.heldM (hS : StrA c bl0 M0 h ss ps tm) : HeldM c (h.blocks ++ bl0) (StrM c M0 h ss ps) :=
  fun d d' hs hM ↦ ⟨hS.held d d' (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_append_right _ hX)) hM.1,
    strAt_held hS.ok d d' hs hM.2⟩

/-- **The lookup's table**, when it has a block. -/
theorem StrA.tab (hS : StrA c bl0 M0 h ss ps tm) (h0 : h.t.mask ≠ 0) :
    TabIn (h.blocks ++ bl0) (StrM c M0 h ss ps) h.ctrl h.t tm where
  rep := hS.ok.rep
  blk := mem_t (tab_block h0)
  bytes _ hd := hd.2.tab.bytes

/-- **The entries the lookup compares with.** -/
theorem StrA.ent (hS : StrA c bl0 M0 h ss ps tm) : TabEnt (StrM c M0 h ss ps) h.ctrl h.t := fun i hi hf ↦
  ⟨h.kq i, (hS.ok.key i hi hf).1, fun d hd ↦ by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hd.2.tab.ent i hi hf
    exact ⟨h1, h2, h4, h3⟩⟩

/-- **The pops' and ids' buffers of a hit**: `Xi`, the ids' block, one of `bl0`. -/
theorem StrA.hit (hS : StrA c bl0 M0 h ss ps tm) {g1 : Nat → BitVec 64} (hG : StrG h ss.length g1) {Xi : Region}
    (hXi : Xi ∈ bl0) {j : Nat} (h72 : g1 72 = Xi.1) (h74 : g1 74 = BitVec.ofNat 64 j) (hj : 4 * j + 4 ≤ Xi.2)
    (hn : 0 < ss.length) :
    HitH (h.blocks ++ bl0) g1 tm (h.p.ptr, 8 * h.p.cap.toNat) Xi ss.length j := by
  have hp : (h.p.ptr, 8 * h.p.cap.toNat) ∈ h.p.block 8 := by
    rw [vec_block hn hS.ok.pLe]
    exact List.mem_singleton_self _
  have hlt := hS.ok.lt32
  exact
    { pB := mem_p hp
      iB := List.mem_append_right _ hXi
      ne := (List.nodup_append.mp hS.nd).2.2 _ (List.mem_append_right _ (List.mem_append_left _ hp)) _ hXi
      p1 := hG.g60
      i1 := h72
      cnt := hG.g61
      len := h74
      lt := by omega
      pLe := by have := hS.ok.pLe; show _ ≤ 8 * h.p.cap.toNat; omega
      iLe := hj
      ids := fun s w hw ↦ ((hS.ok.map s w).mp hw).1 }

end

/-! ## One buffer apart from the others -/

theorem perm_t :
    (h.blocks ++ bl0).Perm (HashTable.block 24 h.ctrl h.t.mask ++ (h.s.block 40 ++ (h.p.block 8 ++ bl0))) :=
  List.perm_iff_count.mpr fun a ↦ by
    simp only [StrHdr.blocks, List.count_append]
    omega

theorem perm_p :
    (h.blocks ++ bl0).Perm (h.p.block 8 ++ (h.s.block 40 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0))) :=
  List.perm_iff_count.mpr fun a ↦ by
    simp only [StrHdr.blocks, List.count_append]
    omega

theorem perm_s :
    (h.blocks ++ bl0).Perm (h.s.block 40 ++ (h.p.block 8 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0))) :=
  List.perm_iff_count.mpr fun a ↦ by
    simp only [StrHdr.blocks, List.count_append]
    omega

theorem vec_one (x : VecHdr) (size : Nat) : (x.block size).length ≤ 1 := by
  unfold VecHdr.block
  split <;> simp

theorem tab_one (ctrl : BitVec 64) (m : Nat) : (HashTable.block 24 ctrl m).length ≤ 1 := by
  unfold HashTable.block
  split <;> simp

#guard_axioms StrA.heldM
#guard_axioms StrA.hit

end

end ProverX64V3Clmul.Execute.ExecOnce
