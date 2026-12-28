module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksLeaves
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel

/-!
# `merge`'s links in `segments::run` (x86-64): an item's key in memory's links, the states

- `PrG`, `CdG`: hashbrown's probe for a key at a group, and a matching byte of it (`HeldEnv`'s `Pr`, `Cd` for any key
  and value);
- `LX`: the item (its machine `m1`, its key); `LG`: memory's links; `LX.S`, `LX.In`: `LkS`, `LkIn` for them;
- `LX.leafQ`, `LX.leafC`: the item across a leaf;
- `LX.W`: the item's `Vec` and the frame's words; `LX.MapOk`: the map across the item;
- `LX.Rg`, `LX.H2`: the probe's registers; `LX.Ml`, `LX.Mc`: the states at `2882` and `2894`;
- `LX.Hit`, `LX.Miss`, `LX.Full`: the probe's ends: the key's bucket (`2949`), no such key (`2914`), no room left
  (`reserve_rehash`'s call).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32 h2)

open ProverAsm.Model.Segments (foldHash)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.Links

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty stepPos bitInv_next bitInv_none probe_miss probe_step
  hasEmpty_of_rep)

open ProverX64V3Clmul.Pool.Fixups (byteV ctz_spec)

@[expose] public section

/-! ## The probe -/

section

variable {K V : Type} [DecidableEq K]

/-- **The probe for `k` at the group at `pos`**, stride `stride`, `F` groups allowed: `find` is the probe from here, and
the group `n` steps on holds an `EMPTY` byte. -/
structure PrG (hash : K → Nat) (T : HashTable.RawTable K V) (k : K) (F n pos stride : Nat) : Prop where
  eq : T.find hash k = T.probe hash k F pos stride
  lt : n < F
  ends : HasEmpty T (stepPos T.mask n pos stride)
  le : pos ≤ T.mask

/-- The bucket of the lowest set bit of the mask `R` of the group at `pos`. -/
def idxG (mask pos R : Nat) : Nat := (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask

/-- **A matching byte left** in the group at `pos`: the mask `R` from byte `j0` on. -/
structure CdG (hash : K → Nat) (T : HashTable.RawTable K V) (k : K) (pos R j0 : Nat) : Prop where
  nz : R ≠ 0
  lt : R < 2 ^ 16
  bits : BitInv hash T k pos R j0

end

/-! ## The item -/

/-- **An item**: the call, its state and machine at the item, the blocks, output `j`, the item's key. -/
structure LX [Kraken.Labels] where
  c : Ctx
  σ1 : RtState
  B1 : List Region
  rest : List Region
  tb : Option GPowHdr
  it : BitVec 64
  ob : BitVec 64
  L : Nat
  j : Nat
  m1 : MachineData
  key : UInt32

/-- **Memory's links**: the runtime's state, the control bytes, the table, its map, its `Vec`s. -/
structure LG where
  σ : RtState
  ctrl : BitVec 64
  g : LinkG
  mp : UInt32 → Option (List Nat)
  lvh : Nat → VecHdr

namespace LX

variable [Host] (X : LX)

/-- Output `j`. -/
abbrev o : BitVec 64 := slot X.ob X.j

/-- What holds at the item's machine. -/
abbrev S : Prop := LkS X.c X.σ1 X.B1 X.rest X.tb X.it X.ob X.L X.j X.m1

/-- **Inside the item**, memory's links `s`. -/
abbrev In (s : LG) (m : MachineData) : Prop := LkIn X.c X.σ1 X.B1 X.o X.m1 s.σ s.ctrl s.g s.mp s.lvh m

/-- **The item's `Vec` and the frame's words at `m1`**: the key's `h2` at `648`, the length and the pointer of `l`'s
`Vec` at `168` and `296`, its block one of the function's others. -/
structure W (l : List Nat) (vp : BitVec 64) (cap : Nat) : Prop where
  h2W : WordAt X.m1.dmem (X.c.R + 648#64) 8 (HashTable.h2 (foldHash32 X.key)).toNat
  lenW : WordAt X.m1.dmem (X.c.R + 168#64) 8 l.length
  ptrW : WordAt X.m1.dmem (X.c.R + 296#64) 8 vp.toNat
  src : (vp, 4 * cap) ∈ X.rest
  pos : 0 < l.length
  le : l.length ≤ cap
  elems : ElemsAt X.m1.dmem vp l

/-- **The map across the item**: memory's links are `f`, no entry but the key's empty. -/
def MapOk (f : Nat → List Nat) (mp : UInt32 → Option (List Nat)) : Prop :=
  linksOf mp = f ∧ ∀ k l, k ≠ X.key → mp k = some l → l ≠ []

/-- **The registers of the probe**: the table, the hash, the key. -/
structure Rg (s : LG) (m : MachineData) : Prop where
  rax : m.regs.get64 .rax = s.ctrl
  rcx : m.regs.get64 .rcx = BitVec.ofNat 64 s.g.mask
  rbp : m.regs.get64 .rbp = BitVec.ofNat 64 (foldHash32 X.key)
  r14 : m.regs.get64 .r14 = BitVec.ofNat 64 X.key.toNat

/-- XMM0 holds the key's `h2` in every byte. -/
def H2 (m : MachineData) : Prop := ∃ a, Vec2 (m.zmms.get512 .mm0) a a ∧ H2W a X.key.toNat

/-- **At `2882`**: the group at `pos`. -/
structure Ml (s : LG) (F n pos stride : Nat) (st : MachineState) : Prop where
  at' : X.c.At 2882 st
  inn : X.In s st.data
  rg : X.Rg s st.data
  h2 : X.H2 st.data
  pr : PrG foldHash32 s.g X.key F n pos stride
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 pos
  rdx : (st.data.regs.get64 .rdx).toNat = stride % 2 ^ 64

/-- **At `2894`**: the bucket of the lowest matching byte of the mask `R`. -/
structure Mc (s : LG) (F n pos stride R j0 : Nat) (st : MachineState) : Prop where
  at' : X.c.At 2894 st
  inn : X.In s st.data
  rg : X.Rg s st.data
  h2 : X.H2 st.data
  pr : PrG foldHash32 s.g X.key F n pos stride
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 pos
  rdx : (st.data.regs.get64 .rdx).toNat = stride % 2 ^ 64
  cd : CdG foldHash32 s.g X.key pos R j0
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 R
  r13 : st.data.regs.get64 .r13 = linkBucket s.ctrl (idxG s.g.mask pos R) + 32#64
  grp : ∃ a b, Vec2 (st.data.zmms.get512 .mm1) a b ∧ ∀ q < 16,
    (if q / 8 = 0 then a else b).toNat / 2 ^ (8 * (q % 8)) % 256 = (s.g.ctrl (pos + q)).toNat

/-- **At `2949` with the key's bucket `I`**, its end in R13. -/
structure Hit (s : LG) (I : Nat) (st : MachineState) : Prop where
  at' : X.c.At 2949 st
  inn : X.In s st.data
  le : I ≤ s.g.mask
  full : s.g.Full I
  key : s.g.key I = X.key
  r13 : st.data.regs.get64 .r13 = linkBucket s.ctrl I + 32#64

/-- **At `2914` without the key**, a slot free. -/
structure Miss (s : LG) (st : MachineState) : Prop where
  at' : X.c.At 2914 st
  inn : X.In s st.data
  rg : X.Rg s st.data
  none : s.mp X.key = Option.none
  room : 0 < s.g.growth

/-- **At `reserve_rehash`'s entry**: no such key and no slot free; the return is `3001`. -/
structure NoRoom (s : LG) (st : MachineState) : Prop where
  pc : st.pc = Kraken.Labels.label! HashTable.linksRehashLabel
  ret : retOf st.data = Host.addrOf (X.c.k + 3001)
  rsp : rspOf st.data = X.c.R - 8#64
  inn : X.In s st.data
  none : s.mp X.key = Option.none
  rdi : st.data.regs.get64 .rdi = (linkL X.c).hdr
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (foldHash32 X.key)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 X.key.toNat

end LX

end

public section

section

variable {K V : Type} [DecidableEq K] {hash : K → Nat} {T : HashTable.RawTable K V} {k : K}
  {F n pos stride R j0 : Nat}

theorem PrG.start {mp : K → Option V} (hr : T.Rep hash mp) (k : K) :
    ∃ n, PrG hash T k (T.mask + 1) n (hash k &&& T.mask) 0 := by
  obtain ⟨n, hn, he⟩ := hasEmpty_of_rep hr (hash k)
  exact ⟨n, rfl, hn, he, Nat.and_le_right⟩

/-- No matching byte left, an `EMPTY` byte: a miss. -/
theorem PrG.miss (h : PrG hash T k F n pos stride) (hb : BitInv hash T k pos 0 j0) (he : HasEmpty T pos) :
    T.find hash k = none := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := h.lt; omega⟩
  rw [h.eq]
  exact probe_miss (bitInv_none hb) he

/-- No matching byte left, no `EMPTY` byte: the next group. -/
theorem PrG.next (h : PrG hash T k F n pos stride) (hb : BitInv hash T k pos 0 j0) (he : ¬ HasEmpty T pos) :
    ∃ n' F', n = n' + 1 ∧ PrG hash T k F' n' ((pos + stride + 16) &&& T.mask) (stride + 16) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by have := h.lt; omega⟩
  cases n with
  | zero => exact absurd h.ends he
  | succ n =>
    exact ⟨n, F', rfl, h.eq.trans (probe_step (bitInv_none hb) he), by have := h.lt; omega, h.ends,
      Nat.and_le_right⟩

/-- **The lowest matching byte's bucket** is a full one. -/
theorem CdG.full (h : CdG hash T k pos R j0) (hs : T.Shape) (hp : pos ≤ T.mask) (hk : hash k < 2 ^ 64) :
    idxG T.mask pos R ≤ T.mask ∧ T.Full (idxG T.mask pos R) := by
  obtain ⟨hbit, -, hb16⟩ := ctz_spec h.lt h.nz
  obtain ⟨-, -, hc⟩ := h.bits.lowest_ge hbit
  have hlt : (T.ctrl (pos + (BitVec.ofNat 32 R).ctz.toNat)).toNat < 0x80 := by
    rw [hc]
    exact HashTable.RawTable.h2_lt hk
  refine ⟨Nat.and_le_right, ?_⟩
  unfold HashTable.RawTable.Full idxG
  rw [← hs.ctrl_full hp hb16 hlt]
  exact hlt

/-- It holds another key: the rest of the group. -/
theorem CdG.rest (h : CdG hash T k pos R j0) (hk : T.key (idxG T.mask pos R) ≠ k) :
    ∃ j1, 16 - j1 < 16 - j0 ∧ BitInv hash T k pos (R &&& (R - 1)) j1 := by
  obtain ⟨hbit, hlow, hb16⟩ := ctz_spec h.lt h.nz
  obtain ⟨hge, -, -⟩ := h.bits.lowest_ge hbit
  exact ⟨_, by omega, bitInv_next h.bits hbit hlow hk⟩

end

section

variable [Kraken.Labels] {E : Env}

/-- A bucket's end, `32 i` below the control bytes. -/
theorem eval_bktL {s : Sym} {i : Nat} (h : s.eval E = BitVec.ofNat 64 i) :
    (bktL s).eval E = linkBucket (E.vars 90) i + 32#64 := by
  have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) := by
    have h5 : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5) = BitVec.ofNat 64 i <<< 5 := by
      simp [BinOp.apply, low, ext, shiftCount, shiftMask]
    rw [h5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  show BinOp.apply .sub .W64 (E.vars 90) (BinOp.apply .shl .W64 (s.eval E) (BitVec.ofNat 64 5)) = _
  rw [h, hsh, sub_apply64]
  unfold linkBucket
  rw [show 32 * (i + 1) = 32 * i + 32 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (32 * i) = y
  bv_omega

end

variable [Host] {X : LX} {s : LG} {C : Cut2} {rs : List (Nat × Nat)} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {l : List (Reg64 × Sym)} {i' : Nat}

/-- **The item across a leaf without writes.** -/
theorem LX.leafQ (h : X.In s st.data) (K : Cur X.c C rs X.o g st.data) (g70 : g 70 = st.data.regs.get64 .r12)
    (g71 : g 71 = st.data.regs.get64 .rbx) (g72 : g 72 = st.data.regs.get64 .r15)
    (hm : Match (C.envAt X.c.k g st.data) S st'.data) (hS : LeafQ S l)
    (hpc : st'.pc = Host.addrOf (X.c.k + i')) :
    X.c.At i' st' ∧ X.In s st'.data ∧ st'.data.dmem = st.data.dmem ∧
      ∀ r {v}, lookR l r = some v → st'.data.regs.get64 r = v.eval (C.envAt X.c.k g st.data) := by
  obtain ⟨hmem, hrsp, h12, hbx, h15, hl⟩ := hS
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro K.wf hmem
  exact ⟨⟨hpc, K.rsp hm hrsp⟩, h.move hd hm.df ((hm.regs _ _ h12).trans g70) ((hm.regs _ _ hbx).trans g71)
    ((hm.regs _ _ h15).trans g72), hd, fun _ _ h ↦ hm.regs _ _ (hl _ (lookR_mem h))⟩

/-- **The item across a leaf at a call.** -/
theorem LX.leafC (hX : X.S) (h : X.In s st.data) (K : Cur X.c C rs X.o g st.data)
    (g70 : g 70 = st.data.regs.get64 .r12) (g71 : g 71 = st.data.regs.get64 .rbx)
    (g72 : g 72 = st.data.regs.get64 .r15) (hm : Match (C.envAt X.c.k g st.data) S st'.data) (hS : LeafC S l) :
    rspOf st'.data = X.c.R - 8#64 ∧ X.In s st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (X.c.R - 8#64) 8) ∧
      ∀ r {v}, lookR l r = some v → st'.data.regs.get64 r = v.eval (C.envAt X.c.k g st.data) := by
  obtain ⟨hmem, hrsp, h12, hbx, h15, hl⟩ := hS
  obtain ⟨hk, hw⟩ := K.retWrite hm hmem
  exact ⟨K.rspCall hm hrsp, h.stk hX hk hw hm.df ((hm.regs _ _ h12).trans g70) ((hm.regs _ _ hbx).trans g71)
    ((hm.regs _ _ h15).trans g72), hw, fun _ _ h ↦ hm.regs _ _ (hl _ (lookR_mem h))⟩

omit [Host] in
/-- A key's hash is a word. -/
theorem foldHash32_lt (k : UInt32) : foldHash32 k < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _

/-- **What `find` misses is not in the map.** -/
theorem LX.In.missing (h : X.In s st.data) (hf : s.g.find foldHash32 X.key = none) : s.mp X.key = none := by
  cases hk : s.mp X.key with
  | none => rfl
  | some v =>
    obtain ⟨i, hi, -⟩ := h.lh.tab.rep.find_of_mem hk (foldHash32_lt _)
    rw [hi] at hf
    cases hf

/-- A group's 16 bytes, in region `16`. -/
theorem LX.In.group (h : X.In s st.data) {E : Env} (h0 : E.mem0 = st.data.dmem) {pos : Nat}
    (hb : E.base 16 = s.ctrl + BitVec.ofNat 64 pos) (hp : pos ≤ s.g.mask) :
    ∀ q < 16, byteV E (ProverX64V3Clmul.Execute.WalkMem.Spread.grpL 16) q = (s.g.ctrl (pos + q)).toNat :=
  fun q hq ↦ by
  rw [ProverX64V3Clmul.Execute.WalkMem.Spread.byteV_grpL 16 hq, hb, h0, BitVec.add_assoc, ← BitVec.ofNat_add,
    h.lh.tab.tab.ctrlBytes (pos + q) (by unfold HashTable.ctrlLen; omega), Option.getD_some]

/-- A full bucket's key, in memory. -/
theorem LX.In.keyW (h : X.In s st.data) {I : Nat} (hI : I ≤ s.g.mask) (hf : s.g.Full I) :
    WordAt st.data.dmem (linkBucket s.ctrl I) 4 (s.g.key I).toNat := (h.lh.tab.tab.elems I hI hf).1

/-- `growth_left`, in memory. -/
theorem LX.In.growthW (h : X.In s st.data) :
    WordAt st.data.dmem (X.c.ma + BitVec.ofNat 64 712) 8 s.g.growth := by
  have := h.lh.tab.tab.growth
  rwa [LCtx.hdr, BitVec.add_assoc] at this

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
