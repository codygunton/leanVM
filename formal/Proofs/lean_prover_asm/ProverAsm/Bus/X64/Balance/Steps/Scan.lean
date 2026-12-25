module

public import ProverAsm.Bus.X64.Balance.Steps.Base
public import ProverAsm.Bus.X64.Balance.Shapes.Walks
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverAsm.Contract.Bus.Callees

/-!
# `prove_balance`'s shapes: the scan for the first chunked block

From the shapes' first loop's head (1584) the code scans the `LeafBlock`s (88 bytes each, `kappa` at 40, `rows` at 48,
`KRAt`) for the first with `kappa ≥ 4` (`CHUNKED`): the loop's head `c1584` past `i` blocks, none chunked (`Q1584`);
block `i` read (`c1587`, `Q1587`); the first chunked block found, before `malloc(64)` for the shapes' `Vec` (`c1595`,
`Q1595`). The scan reads only the blocks' array, in a block of `L` (`Scan`), which a leaf that writes only the frame
keeps (`blk_kept`).

Every cut of part B also carries the blocks as the leaf builder's model has them (`BlkG`, `LBsAt`): the model's
`LeafBlock`s from the blocks' array, their terms' buffers in blocks of `L`, which the groups' `delta`s read.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult and_self add_eq load_usize)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- The blocks' `(kappa, rows)`: the `LeafBlock`s' from `p`, 88 bytes each, `kappa` at 40, `rows` at 48. -/
def KRAt (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat)) : Prop :=
  NoWrap p (88 * ks.length) ∧ ∀ j < ks.length, UsizeAt d (off p (88 * j + 40)) (ks.getD j (0, 0)).1 ∧
    UsizeAt d (off p (88 * j + 48)) (ks.getD j (0, 0)).2

/-- The `n` bytes from `b` lie in a block of `L`. -/
def InL (L : List (BitVec 64 × Nat)) (b : BitVec 64) (n : Nat) : Prop :=
  ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2

/-- **The scan** of the blocks' array at `p`, in a block of `L`, past `i` blocks, none of them chunked. -/
def Scan (L : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat)) (i : Nat) : Prop :=
  KRAt d p ks ∧ InL L p (88 * ks.length) ∧ i ≤ ks.length ∧ ∀ j < i, (ks.getD j (0, 0)).1 < 4

/-- A byte of the `n` bytes from `b`, which lie in a block of `L`. -/
theorem InL.byte {L : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : InL L b n) (hnw : NoWrap b n) {o : Nat}
    (ho : o < n) : InBlk L (b + BitVec.ofNat 64 o) := by
  obtain ⟨x, hx, h1, h2⟩ := h
  unfold NoWrap at hnw
  exact ⟨x, hx, by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩

/-- A byte of blocks `L'`, all of them blocks of `L`, is a byte of blocks of `L`. -/
theorem inBlk_sub {L L' : List (BitVec 64 × Nat)} (hs : ∀ x ∈ L', x ∈ L) {q : BitVec 64} (h : InBlk L' q) :
    InBlk L q := by
  obtain ⟨x, hx, h1, h2⟩ := h
  exact ⟨x, hs x hx, h1, h2⟩

/-! ## The blocks as the model has them -/

/-- The `n` bytes from `b` in `d'` are those from `a` in `d`. -/
def Moved (d : DataMem) (a : BitVec 64) (d' : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ o < n, d'.get? (b + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o)

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
abbrev Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop := Moved d a d' a n

theorem Moved.sub {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : Moved d a d' b n) {k m : Nat} (hk : k + m ≤ n) :
    Moved d (off a k) d' (off b k) m := fun o ho => by
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Moved.head {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : Moved d a d' b n) {m : Nat} (hm : m ≤ n) :
    Moved d a d' b m := fun o ho => h o (by omega)

theorem bytes_move {d d' : DataMem} {a b : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (he : Moved d a d' b bs.length) : BytesAt d' b bs := fun i hi => (he i hi).trans (h i hi)

theorem usize_move {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : UsizeAt d a n) (he : Moved d a d' b 8) :
    UsizeAt d' b n :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi
      exact hi
    rw [he i hl]
    exact h.2 i hi⟩

theorem vec_move {d d' : DataMem} {a b p : BitVec 64} {n : Nat} (h : VecAt d a p n) (he : Moved d a d' b 24) :
    VecAt d' b p n := by
  obtain ⟨cap, h1, h2, h3, h4⟩ := h
  exact ⟨cap, usize_move h1 (he.head (by omega)), usize_move h2 (he.sub (by omega)),
    usize_move h3 (he.sub (by omega)), h4⟩

open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt) in
theorem term_move {d d' : DataMem} {a b : BitVec 64} {t : ProverAsm.Model.Bus.Leaves.Term} (h : TermAt d a t)
    (he : Moved d a d' b 48) : TermAt d' b t := by
  obtain ⟨hs, hb⟩ := h
  refine ⟨?_, bytes_move hb (he.sub (by rw [LayoutTables.E_toBytes_length]))⟩
  have e0 : Moved d a d' b 8 := he.head (by omega)
  rcases t with ⟨_ | _ | _, c⟩ <;> dsimp only at hs ⊢
  · exact ⟨usize_move hs.1 e0, usize_move hs.2 (he.sub (by omega))⟩
  · exact ⟨usize_move hs.1 e0, usize_move hs.2.1 (he.sub (by omega)), usize_move hs.2.2 (he.sub (by omega))⟩
  · exact usize_move hs e0

open ProverAsm.Contract.Bus.Callees (TermAt) in
/-- **Terms moved**: the `48 n` bytes of `n` terms at `tp` in `d` at `tp'` in `d'`. -/
theorem termbuf_move {d d' : DataMem} {tp tp' : BitVec 64} {ts : Array ProverAsm.Model.Bus.Leaves.Term}
    (h : ∀ i (h : i < ts.size), TermAt d (off tp (48 * i)) ts[i]) (he : Moved d tp d' tp' (48 * ts.size)) :
    ∀ i (h : i < ts.size), TermAt d' (off tp' (48 * i)) ts[i] := fun i hi =>
  term_move (h i hi) (he.sub (by omega))

open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt) in
theorem terms_agree {d d' : DataMem} {a tp : BitVec 64} {ts : Array ProverAsm.Model.Bus.Leaves.Term}
    (h : TermsAt d a tp ts) (ha : Agree d d' a 24) (ht : Agree d d' tp (48 * ts.size)) : TermsAt d' a tp ts :=
  ⟨vec_move h.1 ha, termbuf_move h.2 ht⟩

open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt) in
/-- **A `LeafBlock` in memory that agrees** on its 88 bytes and its terms'. -/
theorem lb_agree {d d' : DataMem} {a tp : BitVec 64} {lb : ProverAsm.Model.Bus.Leaves.LeafBlock}
    (h : LeafBlockAt d a tp lb) (ha : Agree d d' a 88) (ht : Agree d d' tp (48 * lb.terms.size)) :
    LeafBlockAt d' a tp lb := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨terms_agree h0 (ha.head (by omega)) ht, usize_move h1 (ha.sub (by omega)), usize_move h2 (ha.sub (by omega)),
    usize_move h3 (ha.sub (by omega)), usize_move h4 (ha.sub (by omega)),
    bytes_move h5 (ha.sub (by simp [LayoutTables.E_toBytes_length])), bytes_move h6 (ha.sub (by simp))⟩

/-- The `n` bytes from `b` in a block of `L`, where memory agrees on the blocks' bytes. -/
theorem InL.agree {L : List (BitVec 64 × Nat)} {d d' : DataMem} {b : BitVec 64} {n : Nat} (h : InL L b n)
    (hnw : NoWrap b n) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : Agree d d' b n := fun _ ho =>
  hk _ (h.byte hnw ho)

open ProverAsm.Contract.Bus.Callees (LeafBlockAt) in
/-- **The blocks' `LeafBlock`s**: from `p` (its `88 n` bytes in a block of `L`, not wrapping) the leaf builder's
model's `lbs`, whose `(kappa, rows)` are `ks`, each of at most `2 ^ 40` terms (which rules out the delta's `grow_one`
`CapacityOverflow`; a hypothesis on the leaf builder's blocks until part A ties them to the model's); block `j`'s
terms at `tps j`, their bytes in a block of `L`, not wrapping. -/
def LBsAt (L : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat)) : Prop :=
  InL L p (88 * ks.length) ∧ NoWrap p (88 * ks.length) ∧
    ∃ (lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock) (tps : Nat → BitVec 64),
      lbs.map (fun b => (b.kappa, b.rows)) = ks ∧ (∀ b ∈ lbs, b.terms.size ≤ 2 ^ 40) ∧ ∀ j (h : j < lbs.length),
        LeafBlockAt d (off p (88 * j)) (tps j) lbs[j] ∧ (0 < lbs[j].terms.size → InL L (tps j) (48 * lbs[j].terms.size)) ∧
          NoWrap (tps j) (48 * lbs[j].terms.size)

/-- The blocks' `LeafBlock`s where memory agrees on the blocks' bytes. -/
theorem LBsAt.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    (h : LBsAt L d p ks) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : LBsAt L d' p ks := by
  obtain ⟨hL, hnw, lbs, tps, hks, hT, hb⟩ := h
  have hn : lbs.length = ks.length := by rw [← hks, List.length_map]
  refine ⟨hL, hnw, lbs, tps, hks, hT, fun j hj => ?_⟩
  obtain ⟨hlb, hin, hnw'⟩ := hb j hj
  refine ⟨lb_agree hlb ((hL.agree hnw hk).sub (by rw [← hn]; omega)) ?_, hin, hnw'⟩
  rcases Nat.eq_zero_or_pos lbs[j].terms.size with h0 | h0
  · intro _ ho
    rw [h0] at ho
    omega
  · exact (hin h0).agree hnw' hk

/-- The blocks' `LeafBlock`s in more blocks. -/
theorem LBsAt.mono {L L' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    (h : LBsAt L d p ks) (hL : ∀ x ∈ L, x ∈ L') : LBsAt L' d p ks := by
  have m : ∀ {b n}, InL L b n → InL L' b n := fun ⟨x, hx, h1, h2⟩ => ⟨x, hL x hx, h1, h2⟩
  obtain ⟨hp, hnw, lbs, tps, hks, hT, hb⟩ := h
  exact ⟨m hp, hnw, lbs, tps, hks, hT, fun j hj => ⟨(hb j hj).1, fun h0 => m ((hb j hj).2.1 h0), (hb j hj).2.2⟩⟩

open ProverAsm.Contract.Bus.Callees (LeafBlockAt) in
/-- **The blocks' `LeafBlock`s are `lbs`**: `LBsAt` with the model's blocks named. -/
def LBsOf (L : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat))
    (lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock) : Prop :=
  InL L p (88 * ks.length) ∧ NoWrap p (88 * ks.length) ∧ lbs.map (fun b => (b.kappa, b.rows)) = ks ∧
    (∀ b ∈ lbs, b.terms.size ≤ 2 ^ 40) ∧ ∃ tps : Nat → BitVec 64, ∀ j (h : j < lbs.length),
      LeafBlockAt d (off p (88 * j)) (tps j) lbs[j] ∧ (0 < lbs[j].terms.size → InL L (tps j) (48 * lbs[j].terms.size)) ∧
        NoWrap (tps j) (48 * lbs[j].terms.size)

/-- The blocks' `LeafBlock`s, named. -/
theorem LBsAt.lbsOf {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    (h : LBsAt L d p ks) : ∃ lbs, LBsOf L d p ks lbs := by
  obtain ⟨hL, hnw, lbs, tps, hks, hT, hb⟩ := h
  exact ⟨lbs, hL, hnw, hks, hT, tps, hb⟩

theorem LBsOf.lbsAt {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBsOf L d p ks lbs) : LBsAt L d p ks := by
  obtain ⟨hL, hnw, hks, hT, tps, hb⟩ := h
  exact ⟨hL, hnw, lbs, tps, hks, hT, hb⟩

theorem LBsOf.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBsOf L d p ks lbs)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : LBsOf L d' p ks lbs := by
  obtain ⟨hL, hnw, hks, hT, tps, hb⟩ := h
  have hn : lbs.length = ks.length := by rw [← hks, List.length_map]
  refine ⟨hL, hnw, hks, hT, tps, fun j hj => ?_⟩
  obtain ⟨hlb, hin, hnw'⟩ := hb j hj
  refine ⟨lb_agree hlb ((hL.agree hnw hk).sub (by rw [← hn]; omega)) ?_, hin, hnw'⟩
  rcases Nat.eq_zero_or_pos lbs[j].terms.size with h0 | h0
  · intro _ ho
    rw [h0] at ho
    omega
  · exact (hin h0).agree hnw' hk

theorem LBsOf.mono {L L' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBsOf L d p ks lbs) (hL : ∀ x ∈ L, x ∈ L') :
    LBsOf L' d p ks lbs := by
  have m : ∀ {b n}, InL L b n → InL L' b n := fun ⟨x, hx, h1, h2⟩ => ⟨x, hL x hx, h1, h2⟩
  obtain ⟨hp, hnw, hks, hT, tps, hb⟩ := h
  exact ⟨m hp, hnw, hks, hT, tps, fun j hj => ⟨(hb j hj).1, fun h0 => m ((hb j hj).2.1 h0), (hb j hj).2.2⟩⟩

/-- **The blocks' `Vec` in the frame**: its buffer `p` at `656(%rsp)` (ghost 1082), its length at `664(%rsp)`
(1083); the blocks as the model has them, in blocks of `L` (`LBsAt`), each `kappa` below 64 (a bounded layout's,
which `tasks`' `next` needs), at most `201` of them (three sides of at most `67` blocks, a bounded layout's, which
rules out the grow sites' `CapacityOverflow`). -/
def BlkG (L : List (BitVec 64 × Nat)) (d : DataMem) (g : Nat → BitVec 64) (p : BitVec 64)
    (ks : List (Nat × Nat)) : Prop :=
  g 1082 = p ∧ g 1083 = BitVec.ofNat 64 ks.length ∧ LBsAt L d p ks ∧ (∀ x ∈ ks, x.1 < 64) ∧ ks.length ≤ 201

/-- The blocks' `Vec` in the frame, under ghosts that read `1082` and `1083` as they were, where memory agrees on
the blocks' bytes. -/
theorem BlkG.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {g g' : Nat → BitVec 64} {p : BitVec 64}
    {ks : List (Nat × Nat)} (h : BlkG L d g p ks) (h1 : g' 1082 = g 1082) (h2 : g' 1083 = g 1083)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : BlkG L d' g' p ks :=
  ⟨h1.trans h.1, h2.trans h.2.1, h.2.2.1.keep hk, h.2.2.2⟩

/-- The blocks' `Vec` in the frame, in more blocks. -/
theorem BlkG.mono {L L' : List (BitVec 64 × Nat)} {d : DataMem} {g : Nat → BitVec 64} {p : BitVec 64}
    {ks : List (Nat × Nat)} (h : BlkG L d g p ks) (hL : ∀ x ∈ L, x ∈ L') : BlkG L' d g p ks :=
  ⟨h.1, h.2.1, h.2.2.1.mono hL, h.2.2.2⟩

/-- **At the scan's head** (1584): R12 (ghost 32) at block `i`, R13 (33) past the last, RAX (31) the bytes left. -/
def Q1584 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks i, Scan L d.dmem p ks i ∧ g 32 = off p (88 * i) ∧ g 33 = off p (88 * ks.length) ∧
    g 31 = BitVec.ofNat 64 (88 * (ks.length - i)) ∧ BlkG L d.dmem g p ks

/-- **Block `i` read** (1587): its address region 7's base (ghost 100), R13 (32) past the last, RAX (31) the bytes
left, at least one block. -/
def Q1587 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks i, Scan L d.dmem p ks i ∧ i < ks.length ∧ g 100 = off p (88 * i) ∧ g 32 = off p (88 * ks.length) ∧
    g 31 = BitVec.ofNat 64 (88 * (ks.length - i)) ∧ BlkG L d.dmem g p ks

/-- **The first chunked block**, `i` (1595): its `kappa` in RBX (ghost 31), its `rows` in R14 (35), `64` in RDI (32),
R12 (33) at block `i + 1`, R13 (34) past the last. -/
def Q1595 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks i, Scan L d.dmem p ks i ∧ i < ks.length ∧ 4 ≤ (ks.getD i (0, 0)).1 ∧
    g 31 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧ g 35 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 ∧
    g 32 = BitVec.ofNat 64 64 ∧ g 33 = off p (88 * (i + 1)) ∧ g 34 = off p (88 * ks.length) ∧ BlkG L d.dmem g p ks

/-! ## The blocks' array kept -/

theorem off_toNat {p : BitVec 64} {o : Nat} (h : p.toNat + o < 2 ^ 64) : (off p o).toNat = p.toNat + o :=
  toNat_add_ofNat _ _ h

/-- **The scan across a step** that keeps the blocks' bytes. -/
theorem Scan.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)} {i : Nat}
    (h : Scan L d p ks i) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : Scan L d' p ks i := by
  obtain ⟨⟨hnw, hkr⟩, hL, hi, hs⟩ := h
  have hb : ∀ o, o + 8 ≤ 88 * ks.length → ∀ t < 8,
      d'.get? (off p o + BitVec.ofNat 64 t) = d.get? (off p o + BitVec.ofNat 64 t) := fun o ho t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (hL.byte hnw (by omega))
  refine ⟨⟨hnw, fun j hj => ?_⟩, hL, hi, hs⟩
  obtain ⟨h1, h2⟩ := hkr j hj
  exact ⟨UsizeAt.of_eq h1 (hb _ (by omega)), UsizeAt.of_eq h2 (hb _ (by omega))⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A byte a frame write reaches** (region 0, below the pushes) is on the entry's stack. -/
theorem frame_write (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) {d : MachineData}
    {q : Nat × Nat × Nat} (hq0 : q.1 = 0) (hq : q.2.2 ≤ 2416) {p : BitVec 64}
    (hp : InLim (A.envAt k g d) [q] p) : scratchRet m0 S p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hp
  rw [List.mem_singleton] at hq'
  subst hq'
  have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
  have hfz : fsz = 2464 := rfl
  rcases hreg q'.1 b sz hb' with ⟨-, rfl, rfl⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
    rw [toNat_sub_ofNat (by omega)] at h1 h2
    unfold scratchRet
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  · exact absurd hq0 h0
  · exact absurd hq0 h0

/-- **A leaf that writes only the frame** keeps the blocks' bytes. -/
theorem blk_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 A entryB g L) (hB : Blocks σ0 m0 σ st'.data L) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : LimOk A entryB lim = true) (h0 : lim.all (·.1 == 0) = true) :
    ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  hm.sameOutside_within hA.wf hw q fun ⟨r, hr, hrest⟩ => by
    have hr0 : r.1 = 0 := by simpa using List.all_eq_true.mp h0 r hr
    have hrl := List.all_eq_true.mp hl r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrl
    have h2416 : r.2.2 ≤ 2416 := by
      rcases hrl.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp [hr0] at h
    have hs := frame_write h hS hreg hr0 h2416 ⟨r, List.mem_singleton_self _, hrest⟩
    exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB hq).1

end

/-! ## The edges -/

/-- A cut with `rsF` only has no region from 7 on. -/
theorem no_new {B : Cut2} (hlen : B.rs.length = 7) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h7 : 7 ≤ r) (hb : (B.regions g)[r]? = some (b, n)) : False := by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

/-- A cut with `rsF` and region 7: its regions from 7 on are region 7. -/
theorem only7 {B : Cut2} (hlen : B.rs.length = 8) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h7 : 7 ≤ r) (hb : (B.regions g)[r]? = some (b, n)) : r = 7 := by
  rw [Cut.regions_get] at hb
  refine Classical.byContradiction fun hc => ?_
  rw [List.getElem?_eq_none (by omega)] at hb
  cases hb

/-- Region 7 of a cut with `rsF` then `(j, n)`. -/
theorem region7 {B : Cut2} {j n : Nat} (hrs : B.rs = rsF ++ [(j, n)]) (g : Nat → BitVec 64) :
    (B.regions g)[7]? = some (g j, n) := by
  rw [Cut.regions_get, hrs, rsF_eq]
  rfl

/-- `off p o` moved on by `88`. -/
theorem off_add88 (p : BitVec 64) (i : Nat) : off p (88 * i) + BitVec.ofInt 64 88 = off p (88 * (i + 1)) := by
  rw [show BitVec.ofInt 64 88 = BitVec.ofNat 64 88 from rfl, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- `addq $-88` of the bytes left. -/
theorem left_sub88 {n i : Nat} (hi : i < n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (BitVec.ofNat 64 (88 * (n - i))) =
      BitVec.ofNat 64 (88 * (n - (i + 1))) := by
  rw [add_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Block `i`'s `kappa` and `rows`**, read through a region at it. -/
theorem kr_load [Kraken.Labels] {L : List (BitVec 64 × Nat)} {env : Env} {p : BitVec 64} {ks : List (Nat × Nat)}
    {i j : Nat} (hsc : Scan L env.mem0 p ks j) (hi : i < ks.length) {r : Nat} (hb : env.base r = off p (88 * i)) :
    env.load r 40 8 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧ env.load r 48 8 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 := by
  have e : ∀ o, env.base r + BitVec.ofNat 64 o = off p (88 * i + o) := fun o => by
    rw [hb, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨h1, h2⟩ := hsc.1.2 i hi
  exact ⟨load_usize (by rw [e]; exact h1), load_usize (by rw [e]; exact h2)⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- An edge's writes and ghosts, from its check. -/
theorem edge_parts {A B : Cut2} {lf : Leaf} {σ : List (Nat × Sym)} {wo : Option (List Write)}
    (hok : leafOk A (.edge B 7 (some σ) wo) lf = true) :
    sigmaOf A B lf.S = σ ∧ writesWithin lf.S (limOf lf.S) = true ∧ LimOk A entryB (limOf lf.S) = true :=
  ⟨leafOk_edge_sigma hok, leafOk_edge_within hok, limOk_of (leafOk_edge_low hok).1⟩

/-- **The scan's next block** (1584 to 1587): bytes left, block `i` read. -/
theorem e1584_1587 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 Q1584) g st)
    {lf : Leaf} {wo : Option (List Write)}
    (hok : leafOk c1584 (.edge c1587 7 (some [(100, .var 32), (32, .var 33)]) wo) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1584.envAt k g st.data) k st') (hnz : g 31 ≠ 0)
    (h0 : (limOf lf.S).all (·.1 == 0) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1587 (BaseB rt S σ0 m0 a c1587 Q1587)
      (gOf (sigmaOf c1584 c1587 lf.S) (c1584.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  refine edge_step h hS hA (List.append_nil _).symm rfl rfl (by decide) (by decide) (bx := []) rfl hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨p, ks, i, hsc, h32, h33, h31, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw (limOk_of hlim) h0
  have hnw := hsc.1.1
  unfold NoWrap at hnw
  have hi : i < ks.length := by
    rcases Nat.lt_or_ge i ks.length with h | h
    · exact h
    · exfalso
      apply hnz
      rw [h31, show ks.length - i = 0 by omega]
      rfl
  have hg100 : gOf (sigmaOf c1584 c1587 lf.S) (c1584.envAt k g st.data) 100 = g 32 := by
    rw [hσ]; rfl
  have hg32 : gOf (sigmaOf c1584 c1587 lf.S) (c1584.envAt k g st.data) 32 = g 33 := by
    rw [hσ]; rfl
  have hg31 : gOf (sigmaOf c1584 c1587 lf.S) (c1584.envAt k g st.data) 31 = g 31 := by
    rw [hσ]; rfl
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne hb hb2 _ => ?_, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), p, ks, i, hsc.keep hk, hi, by rw [hg100, h32], by rw [hg32, h33], by rw [hg31, h31],
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl) hk⟩
  · rw [Cut.regions_get] at hb
    have hr : r = 7 := by
      rcases Nat.lt_or_ge r 8 with h8 | h8
      · omega
      · rw [List.getElem?_eq_none (by simp [c1587, rsF_eq]; omega)] at hb; cases hb
    subst hr
    simp only [show c1587.rs = rsF ++ [(100, 88)] from rfl, rsF_eq, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨x, hx, hx1, hx2⟩ := hsc.2.1
    refine ⟨x, hx, ?_, ?_⟩ <;> rw [hg100, h32, off_toNat (by omega)] <;> omega
  · have hl8 : c1587.rs.length = 8 := rfl
    have hr : r < 8 := by
      rw [Cut.regions_get] at hb
      exact Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    have hr2 : r2 < 8 := by
      rw [Cut.regions_get] at hb2
      exact Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hb2; cases hb2
    omega


/-- **Back to the scan's head** (1587 to 1584): block `i` not chunked. -/
theorem e1587_1584 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1587 (BaseB rt S σ0 m0 a c1587 Q1587) g st)
    {lf : Leaf} {wo : Option (List Write)} (hok : leafOk c1587 (.edge c1584 7 (some [(31, .bin .add .W64 (.lit 18446744073709551528) (.var 31)),
      (32, .ptr 7 88), (33, .var 32)]) wo) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1587.envAt k g st.data) k st')
    (hc : ((c1587.envAt k g st.data).load 7 40 8).toNat < 4) (h0 : (limOf lf.S).all (·.1 == 0) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 Q1584)
      (gOf (sigmaOf c1587 c1584 lf.S) (c1587.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1587.rs = rsF ++ [(100, 88)] := rfl
  have hlabA : c1587.labels = labsF := rfl
  have hrs : c1584.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1584.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1584.rs.length - 7)).all c1584.born.contains = true := by decide
  have hbd : c1584.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨p, ks, i, hsc, hi, h100, h32, h31, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have hnw := hsc.1.1
  unfold NoWrap at hnw
  have hb7 : (c1587.envAt k g st.data).base 7 = off p (88 * i) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  have hkap := (kr_load (env := c1587.envAt k g st.data) hsc hi hb7).1
  rw [hkap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hsc.1.2 i hi).1.1] at hc
  have hg31 : gOf (sigmaOf c1587 c1584 lf.S) (c1587.envAt k g st.data) 31 =
      BitVec.ofNat 64 (88 * (ks.length - (i + 1))) := by
    rw [hσ]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (g 31) = _
    rw [h31]
    exact left_sub88 hi
  have hg32 : gOf (sigmaOf c1587 c1584 lf.S) (c1587.envAt k g st.data) 32 = off p (88 * (i + 1)) := by
    rw [hσ]
    show (c1587.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p i
  have hg33 : gOf (sigmaOf c1587 c1584 lf.S) (c1587.envAt k g st.data) 33 = g 32 := by
    rw [hσ]; rfl
  obtain ⟨hkr, hL, -, hs⟩ := hsc.keep hk
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), p, ks, i + 1, ⟨hkr, hL, hi, fun j hj => ?_⟩, hg32,
    by rw [hg33, h32], hg31, hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl) hk⟩
  rcases Nat.lt_or_ge j i with hj' | hj'
  · exact hs j hj'
  · obtain rfl : j = i := by omega
    exact hc

/-- **The first chunked block** (1587 to 1595): block `i`'s `kappa` at least 4. -/
theorem e1587_1595 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1587 (BaseB rt S σ0 m0 a c1587 Q1587) g st)
    {lf : Leaf} {wo : Option (List Write)} (hok : leafOk c1587 (.edge c1595 7 (some [(31, .load 7 40 8), (32, .lit 64), (33, .ptr 7 88),
      (34, .var 32), (35, .load 7 48 8)]) wo) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1587.envAt k g st.data) k st')
    (hc : ¬((c1587.envAt k g st.data).load 7 40 8).toNat < 4) (h0 : (limOf lf.S).all (·.1 == 0) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1595 (BaseB rt S σ0 m0 a c1595 Q1595)
      (gOf (sigmaOf c1587 c1595 lf.S) (c1587.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1587.rs = rsF ++ [(100, 88)] := rfl
  have hlabA : c1587.labels = labsF := rfl
  have hrs : c1595.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1595.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1595.rs.length - 7)).all c1595.born.contains = true := by decide
  have hbd : c1595.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨p, ks, i, hsc, hi, h100, h32, h31, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have hb7 : (c1587.envAt k g st.data).base 7 = off p (88 * i) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hkap, hrow⟩ := kr_load (env := c1587.envAt k g st.data) hsc hi hb7
  rw [hkap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hsc.1.2 i hi).1.1] at hc
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), p, ks, i, hsc.keep hk, hi, by omega, ?_, ?_, ?_, ?_, ?_,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl) hk⟩
  · rw [hσ]; exact hkap
  · rw [hσ]; exact hrow
  · rw [hσ]; rfl
  · rw [hσ]
    show (c1587.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p i
  · rw [hσ]; exact h32


/-- **From block `i` read** (`c1587`): back to the scan's head, or the first chunked block. -/
theorem step_c1587 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1587 (BaseB rt S σ0 m0 a c1587 Q1587) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 Q1584) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1595 (BaseB rt S σ0 m0 a c1595 Q1595) g st) st := by
  have hw := w1587_ok
  rw [w1587] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1587 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1587_1584 h hS hA h1 hl ?_ (by unfold limOf; rw [leafOk_edge_ws h1]; rfl))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1587_1595 h hS hA h2 hl ?_ (by unfold limOf; rw [leafOk_edge_ws h2]; rfl))⟩, trivial⟩
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq] at hc
    exact hc
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not] at hc
    exact hc

end


end

end ProverAsm.Bus.X64.Balance.Steps
