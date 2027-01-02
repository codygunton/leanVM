module

public import ProverAsm.Commit.X64.Keep.Lines
public import ProverAsm.Commit.X64.Finish.Nodes
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Commit.X64.Rows.Backing

/-!
# `commit_keeping`'s end, with the blocks of the `ProverData`

`CommitPost` says what the result holds. It does not say that the result's blocks are no worker's scratch line. A later
dispatch may write the lines and free them, so from `CommitPost` alone no block of the codeword, of the table or of the
tree is known to keep its bytes, or to stay live, across `ood_sample`. `CommitEnd` says it (`Made`).

`DataAt`: the `ProverData` at an address, with its blocks made by the commitment, live and off the scratch lines. A
block has the bytes of its `Vec`'s capacity, as the opening takes it. The blocks are pairwise apart (`BlocksApart`).
`DataAt` holds at 3673 (`CommitEnd.parts`), and `DataAt.step` takes it across code that keeps such blocks and copies
the 168 bytes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (DataBufs ProverDataAt)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The stronger end -/

/-- **A block that the commitment made**, from its start `m0`: live, with no byte of a worker's scratch line, its bytes
of the memory that the runtime could change at the start. -/
def Made (σ0 σ : RtState) (T : Nat) (sc : Scratches) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (b : BitVec 64 × Nat) : Prop :=
  b ∈ σ.live ∧ OffLines T lines b ∧ ∀ p, InRange b.1 b.2 p → RtMem σ0 T sc.lines m0.dmem p

/-- The codeword's buffer with its capacity in bytes, if the codeword at `p` keeps one (not tag `2`). -/
def codewordBlock (d : DataMem) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  if wordOf d p 8 = 2 then [] else [(BitVec.ofNat 64 (wordOf d (off p 56) 8), 8 * wordOf d (off p 48) 8)]

/-- **The blocks that the `ProverData` at `p` owns**, each its buffer and its capacity in bytes, as the opening takes
them (`OpenArgs.taken`): the table's evaluations and tables, the tree's nodes, and the codeword's buffer. -/
def dataBlocks (b : DataBufs) (d : DataMem) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  (b.ev, 8 * wordOf d (off p 72) 8) :: (b.tb, tableBytes * wordOf d (off p 96) 8) ::
    (b.nodes, 32 * wordOf d (off p 120) 8) :: codewordBlock d p

/-- The blocks of a positive size are pairwise apart. -/
def BlocksApart (bs : List (BitVec 64 × Nat)) : Prop :=
  bs.Pairwise fun r r' => 0 < r.2 → 0 < r'.2 → Apart r.1 r.2 r'.1 r'.2

/-- **The `ProverData` at `p` with its blocks**: the commitment from `m0` made each block of a positive size, none is
one of the live blocks `os`, and they are pairwise apart; and it has the plan of its commitment for `T` threads. -/
def DataAt (σ0 σ : RtState) (T : Nat) (sc : Scratches) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (msg : List K) (os : List (BitVec 64 × Nat)) (p : BitVec 64) (d : DataMem) : Prop :=
  ∃ b, ProverDataAt d p b (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg ∧
    (∀ r ∈ dataBlocks b d p, 0 < r.2 → Made σ0 σ T sc lines m0 r ∧ r ∉ os) ∧ BlocksApart (dataBlocks b d p) ∧
    Deployment.C4.Target.DataBacking d p T (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg

/-- `CommitPost` with its witnesses named: the runtime at `σ'`, the table's two buffers `ev` and `tb`, the tree's nodes
at `np`. -/
def CommitPostAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : CommitLoc) (msg : List K) (ev tb np : BitVec 64) (m m' : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m; let N := logN - 6 + ρ
  let nLanes := msg.length / 2 ^ (logN - 6); let rw := X64.rowWordsOf nLanes
  let word := committedWord logN ρ msg
  rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc [] lines' m m') ∧
    KeptOff (RtMem σ T sc.lines m.dmem) m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRegions (loc.results m) p ∨ InRegions (loc.frame m) p) ∧
    DigestsAt m'.dmem (loc.root m) [treeRoot N word] ∧
    NttAt m'.dmem (loc.ntt m) ev tb N ∧
    Fresh S σ σ' m m' ev (8 * (nttEvals N).length) ∧ Fresh S σ σ' m m' tb (tableBytes * N) ∧
    CodewordAt m'.dmem (loc.codeword m) N ρ rw (laneMsg msg nLanes rw (2 ^ (logN - 6))) msg ∧
    (∀ b ∈ (CodewordBuf m'.dmem (loc.codeword m)).toList, ∃ n, b.2 ≤ n ∧ Fresh S σ σ' m m' b.1 n) ∧
    UsizeAt m'.dmem (loc.rowWords m) rw ∧
    CutTreeAt m'.dmem (loc.tree m) np N (cutOf N) word ∧
    ∃ n, 32 * (cutNodes N (cutOf N) word).length ≤ n ∧ FreshD S σ σ' T sc.lines m m' np n

/-- **`commit_keeping`'s end**: `CommitPost`, the result's blocks `Made` and pairwise apart, the hole left alone, and the
plan of the commitment in the result. -/
def CommitEnd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 d : MachineData) : Prop :=
  ∃ σ lines ev tb np, CommitPostAt rt S σ0 σ T pool wp cell sc proveCommitLoc msg ev tb np m0 d ∧
    DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
    (∀ b ∈ dataBlocks ⟨ev, tb, np⟩ d.dmem (frameAt m0 2720), 0 < b.2 → Made σ0 σ T sc lines m0 b) ∧
    BlocksApart (dataBlocks ⟨ev, tb, np⟩ d.dmem (frameAt m0 2720)) ∧ HoleKept m0 d ∧
    Deployment.C4.Target.DataBacking d.dmem (frameAt m0 2720) T (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lines : Nat → BitVec 64 × Nat} {msg : List K} {m0 d : MachineData} {b : BitVec 64 × Nat}

theorem CommitEnd.post (h : CommitEnd rt S σ0 T pool wp cell sc msg m0 d) :
    CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 d := by
  obtain ⟨σ, _, ev, tb, np, h, -⟩ := h
  exact ⟨σ, ev, tb, np, h⟩

omit [Kraken.Labels] in
/-- A block handed out along the fragment, off the lines, is one that the commitment made. -/
theorem made_of_freshK (hf : FreshK σ0 σ m0 b d) (hl : OffLines T lines b) : Made σ0 σ T sc lines m0 b := by
  refine ⟨hf.1, hl, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hf.2.2.2.1 hp
  exact (hf.2.2.2.2 i hi).elim .inl fun h => .inr (.inl h)

/-- **`CommitEnd` by parts**: `CommitPost` at one state of the runtime and one set of lines, and the `ProverData`. -/
theorem CommitEnd.parts (h : CommitEnd rt S σ0 T pool wp cell sc msg m0 d) : ∃ σ lines ev tb np,
    CommitPostAt rt S σ0 σ T pool wp cell sc proveCommitLoc msg ev tb np m0 d ∧
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
      DataAt σ0 σ T sc lines m0 msg [] (frameAt m0 2720) d.dmem ∧ HoleKept m0 d := by
  obtain ⟨σ, lines, ev, tb, np, hq, hD, hm, hap, hhole, hbk⟩ := h
  refine ⟨σ, lines, ev, tb, np, hq, hD, ⟨⟨ev, tb, np⟩, ?_, fun r hr h0 => ⟨hm r hr h0, List.not_mem_nil⟩, hap, hbk⟩, hhole⟩
  obtain ⟨-, -, -, -, -, -, -, hN, -, -, hc, -, hrw, ht, -⟩ := hq
  have fa : ∀ j, off (frameAt m0 2720) j = frameAt m0 (2720 + j) := fun j => addr_add _ 2720 j
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [fa]; exact hN
  · rw [fa]; exact ht
  · rw [fa]; exact hrw

end

/-! ## The `ProverData` moved -/

section
variable {d d' : DataMem} {p p' : BitVec 64}

/-- A `usize` copied. -/
theorem usize_copy {v : Nat} (h : UsizeAt d p v)
    (he : ∀ i < 8, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : UsizeAt d' p' v :=
  ⟨h.1, fun i hi => (he i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)).trans (h.2 i hi)⟩

/-- Words in a block that keeps its bytes. -/
theorem ksAt_same {xs : List K} (h : KsAt d p xs)
    (he : ∀ i < 8 * xs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : KsAt d' p xs :=
  ⟨h.1, fun i hi => (he i (by rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi)).trans (h.2 i hi)⟩

/-- **The plan of the commitment** stays in the 168 bytes copied. -/
theorem dataBacking_copy {T logN ρ : Nat} {msg : List K} (h : Deployment.C4.Target.DataBacking d p T logN ρ msg)
    (hs : ∀ i < 168, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    Deployment.C4.Target.DataBacking d' p' T logN ρ msg := by
  have U : ∀ {j v : Nat}, j + 8 ≤ 168 → UsizeAt d (off p j) v → UsizeAt d' (off p' j) v := fun {j v} hj hu =>
    usize_copy hu fun i hi => by
      rw [show off p' j + BitVec.ofNat 64 i = p' + BitVec.ofNat 64 (j + i) from addr_add p' j i,
        show off p j + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (j + i) from addr_add p j i]
      exact hs _ (by omega)
  have U0 : ∀ {v : Nat}, UsizeAt d p v → UsizeAt d' p' v := fun hu => usize_copy hu fun i hi => hs i (by omega)
  exact ⟨U (by decide) h.1, U (by decide) h.2.1, h.2.2.imp U0 (Or.imp (fun h => ⟨U0 h.1, U (by decide) h.2⟩)
    fun h => ⟨U0 h.1, U (by decide) h.2.1, h.2.2⟩)⟩

/-- The words of the 168 bytes copied. -/
theorem wordOf_copy
    (hs : ∀ i < 168, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {j : Nat} (hj : j + 8 ≤ 168) :
    wordOf d' (off p' j) 8 = wordOf d (off p j) 8 := by
  unfold wordOf
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [show off p' j + BitVec.ofNat 64 i = p' + BitVec.ofNat 64 (j + i) from addr_add p' j i,
    show off p j + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (j + i) from addr_add p j i, hs _ (by omega)]

/-- The `ProverData`'s blocks are the same after the copy. -/
theorem dataBlocks_copy (b : DataBufs)
    (hs : ∀ i < 168, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    dataBlocks b d' p' = dataBlocks b d p := by
  have h0 := wordOf_copy hs (j := 0) (by decide)
  rw [show off p' 0 = p' from BitVec.add_zero _, show off p 0 = p from BitVec.add_zero _] at h0
  unfold dataBlocks codewordBlock
  rw [h0, wordOf_copy hs (j := 48) (by decide), wordOf_copy hs (j := 56) (by decide),
    wordOf_copy hs (j := 72) (by decide), wordOf_copy hs (j := 96) (by decide), wordOf_copy hs (j := 120) (by decide)]

/-- A `Vec`'s length is at most the capacity in memory. -/
theorem vecAt_cap {q : BitVec 64} {n : Nat} (h : VecAt d p q n) : n ≤ wordOf d p 8 := by
  obtain ⟨cap, h0, -, -, hle, -⟩ := h
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2]
  exact hle

/-- The codeword's block by its tag and its `Vec`. -/
theorem codewordBlock_eq {t n : Nat} {w : BitVec 64} (ht : UsizeAt d p t) (h2 : t ≠ 2) (hv : VecAt d (off p 48) w n) :
    codewordBlock d p = [(w, 8 * wordOf d (off p 48) 8)] := by
  obtain ⟨_, -, h8, -⟩ := hv
  rw [show off (off p 48) 8 = off p 56 from addr_add p 48 8] at h8
  unfold codewordBlock
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt ht).2, ite_eq_right h2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h8).2,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The `ProverData` copied** from `p` to `p'`: its 168 bytes are the old ones, and its blocks keep their bytes. -/
theorem proverDataAt_copy {b : DataBufs} {logN ρ : Nat} {msg : List K} (h : ProverDataAt d p b logN ρ msg)
    (hs : ∀ i < 168, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hb : ∀ r ∈ dataBlocks b d p, ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) : ProverDataAt d' p' b logN ρ msg := by
  have U : ∀ {j v : Nat}, j + 8 ≤ 168 → UsizeAt d (off p j) v → UsizeAt d' (off p' j) v := fun {j v} hj hu =>
    usize_copy hu fun i hi => by
      rw [show off p' j + BitVec.ofNat 64 i = p' + BitVec.ofNat 64 (j + i) from addr_add p' j i,
        show off p j + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (j + i) from addr_add p j i]
      exact hs _ (by omega)
  have U0 : ∀ {v : Nat}, UsizeAt d p v → UsizeAt d' p' v := fun hu => usize_copy hu fun i hi => hs i (by omega)
  have V : ∀ {j len : Nat} {q : BitVec 64}, j + 24 ≤ 168 → VecAt d (off p j) q len → VecAt d' (off p' j) q len :=
    fun {j len q} hj ⟨cap, h0, h8, h16, r⟩ => by
      rw [show off (off p j) 8 = off p (j + 8) from addr_add p j 8] at h8
      rw [show off (off p j) 16 = off p (j + 16) from addr_add p j 16] at h16
      refine ⟨cap, U (by omega) h0, ?_, ?_, r⟩
      · rw [show off (off p' j) 8 = off p' (j + 8) from addr_add p' j 8]
        exact U (by omega) h8
      · rw [show off (off p' j) 16 = off p' (j + 16) from addr_add p' j 16]
        exact U (by omega) h16
  obtain ⟨⟨u8, u16, u24, deep, maxG, u32, u40, hsd, hdN, hc⟩, ⟨⟨hv, hk⟩, hv2, hk2⟩, ⟨tv, td, t24, t32⟩, hrw⟩ := h
  have hev := hb _ List.mem_cons_self
  have htb := hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnp := hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hcw : ∀ {t len : Nat} {w : BitVec 64}, UsizeAt d p t → t ≠ 2 → VecAt d (off p 48) w len →
      ∀ i < 8 * len, d'.get? (w + BitVec.ofNat 64 i) = d.get? (w + BitVec.ofNat 64 i) := fun ht h2 hv =>
    fun i hi => hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
      rw [codewordBlock_eq ht h2 hv]; exact List.mem_singleton_self _)))) i
        (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 8 (vecAt_cap hv)))
  have e24 : off (off p 72) 24 = off p 96 := addr_add p 72 24
  have e24' : off (off p' 72) 24 = off p' 96 := addr_add p' 72 24
  refine ⟨⟨U (by decide) u8, U (by decide) u16, U (by decide) u24, deep, maxG, U (by decide) u32, U (by decide) u40,
    hsd, hdN, ?_⟩, ⟨⟨V (by decide) hv, ksAt_same hk fun i hi =>
      hev i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 8 (vecAt_cap hv)))⟩, ?_, ksAt_same hk2 fun i hi => htb i ?_⟩,
    ⟨V (by decide) tv, ⟨td.1, fun i hi => (hnp i ?_).trans (td.2 i hi)⟩, ?_, ?_⟩, U (by decide) hrw⟩
  · rcases hc with ⟨ht, w, hv, hk⟩ | ⟨ht, w, xs, ⟨hv, hk⟩, h0, hsub, hx⟩ | ⟨ht, nl, hu, hl⟩
    · exact .inl ⟨U0 ht, w, V (by decide) hv, ksAt_same hk (hcw ht (by decide) hv)⟩
    · exact .inr (.inl ⟨U0 ht, w, xs, ⟨V (by decide) hv, ksAt_same hk (hcw ht (by decide) hv)⟩, h0, hsub, hx⟩)
    · exact .inr (.inr ⟨U0 ht, nl, U (by decide) hu, hl⟩)
  · rw [e24']
    rw [e24] at hv2
    exact V (by decide) hv2
  · rw [ProverAsm.Contract.Commit.length_nttTables, ← Nat.mul_assoc] at hi
    have := vecAt_cap hv2
    rw [e24] at this
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left tableBytes this)
  · rw [ProverAsm.Commit.X64.Finish.length_flatMap_digest] at hi
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 32 (vecAt_cap tv))
  · rw [show off (off p' 120) 24 = off p' 144 from addr_add p' 120 24]
    rw [show off (off p 120) 24 = off p 144 from addr_add p 120 24] at t24
    exact U (by decide) t24
  · rw [show off (off p' 120) 32 = off p' 152 from addr_add p' 120 32]
    rw [show off (off p 120) 32 = off p 152 from addr_add p 120 32] at t32
    exact U (by decide) t32

end

/-- **The `ProverData` across code** from `d` to `d'` that keeps each block that the commitment made, but for the blocks
`os`, and copies the 168 bytes from `p` to `p'` (or leaves them, `p' = p`). -/
theorem DataAt.step {σ0 σ σ' : RtState} {T : Nat} {sc : Scratches} {lines lines' : Nat → BitVec 64 × Nat}
    {m0 : MachineData} {msg : List K} {os os' : List (BitVec 64 × Nat)} {p p' : BitVec 64} {d d' : DataMem}
    (h : DataAt σ0 σ T sc lines m0 msg os p d)
    (hs : ∀ i < 168, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hb : ∀ r, 0 < r.2 → Made σ0 σ T sc lines m0 r → r ∉ os →
      (Made σ0 σ' T sc lines' m0 r ∧ r ∉ os') ∧ ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) :
    DataAt σ0 σ' T sc lines' m0 msg os' p' d' := by
  obtain ⟨b, hd, hm, hap, hbk⟩ := h
  have H : ∀ r ∈ dataBlocks b d p, 0 < r.2 → _ := fun r hr h0 => hb r h0 (hm r hr h0).1 (hm r hr h0).2
  exact ⟨b, proverDataAt_copy hd hs fun r hr i hi =>
    (H r hr (by omega)).2 _ (ProverAsm.Runtime.inRange_add hi), fun r hr h0 =>
      (H r (dataBlocks_copy b hs ▸ hr) h0).1, (dataBlocks_copy b hs).symm ▸ hap, dataBacking_copy hbk hs⟩

#guard_axioms CommitEnd.parts
#guard_axioms DataAt.step

end

end ProverAsm.Commit.X64.Keep
