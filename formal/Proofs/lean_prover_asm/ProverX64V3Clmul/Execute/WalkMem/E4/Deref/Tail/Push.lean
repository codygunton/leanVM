module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the push's facts

The facts the row's walks (`RowWalk.lean`) and the pushes (`InChunk.lean`, `NewChunk.lean`) use.

- `sum_le_of_disjoint`: pairwise apart regions that do not wrap hold at most `2^64` bytes.
- `Held.rows_le`: a table's `n` rows of `size` bytes, in apart chunks, `size · n ≤ 2^64`; so the
  row count `n + 1` fits a word.
- `On.withPc`: `On` does not read the pc.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-! ## Apart regions hold at most `2^64` bytes -/

/-- **Apart regions that do not wrap** cover a set of their total size below `2^64`. -/
theorem cover_of_disjoint : ∀ {l : List Region}, (∀ r ∈ l, NoWrap r.1 r.2) →
    l.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) →
    ∃ U : Finset Nat, U ⊆ Finset.range (2 ^ 64) ∧ U.card = (l.map (·.2)).sum ∧
      ∀ x ∈ U, ∃ r ∈ l, r.1.toNat ≤ x ∧ x < r.1.toNat + r.2
  | [], _, _ => ⟨∅, by simp, by simp, by simp⟩
  | r :: l, hnw, hp => by
    obtain ⟨hr, hl⟩ := List.pairwise_cons.mp hp
    obtain ⟨U, hU, hc, hm⟩ := cover_of_disjoint (fun x hx ↦ hnw x (List.mem_cons_of_mem _ hx)) hl
    have hnr : r.1.toNat + r.2 ≤ 2 ^ 64 := hnw r List.mem_cons_self
    have hdj : Disjoint (Finset.Ico r.1.toNat (r.1.toNat + r.2)) U := by
      rw [Finset.disjoint_left]
      intro x hx hxU
      obtain ⟨r', hr', h1, h2⟩ := hm x hxU
      have := hr r' hr'
      rw [Finset.mem_Ico] at hx
      unfold Apart at this
      omega
    refine ⟨Finset.Ico r.1.toNat (r.1.toNat + r.2) ∪ U, Finset.union_subset (fun x hx ↦ ?_) hU,
      ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      omega
    · rw [Finset.card_union_of_disjoint hdj, Nat.card_Ico, hc, List.map_cons, List.sum_cons]
      omega
    · rcases Finset.mem_union.mp hx with hx | hx
      · rw [Finset.mem_Ico] at hx
        exact ⟨r, List.mem_cons_self, hx⟩
      · obtain ⟨r', hr', h⟩ := hm x hx
        exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-- **Apart regions that do not wrap hold at most `2^64` bytes.** -/
theorem sum_le_of_disjoint {l : List Region} (hnw : ∀ r ∈ l, NoWrap r.1 r.2)
    (hp : l.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2)) : (l.map (·.2)).sum ≤ 2 ^ 64 := by
  obtain ⟨U, hU, hc, -⟩ := cover_of_disjoint hnw hp
  rw [← hc, ← Finset.card_range (2 ^ 64)]
  exact Finset.card_le_card hU

/-- Chunks of `CHUNK` elements of `size` bytes: their blocks' sizes add to `size · CHUNK` each. -/
theorem chunks_sum {size : Nat} : ∀ {l : List VecHdr}, (∀ ch ∈ l, ch.cap.toNat = chunkRows) →
    ((l.flatMap (·.block size)).map (·.2)).sum = size * chunkRows * l.length
  | [], _ => by simp
  | ch :: l, h => by
    have hc1 := h ch List.mem_cons_self
    have hc : ch.cap ≠ 0 := fun h0 ↦ by simp [h0] at hc1
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      chunks_sum fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
    simp only [VecHdr.block, hc, ite_false, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hc1, List.length_cons]
    ring

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- The `RowSet`'s blocks are among the loop's regions. -/
theorem rowSetBlocks_sublist (s : LS) : (rowSetBlocks s.rh).Sublist (s.regions c) :=
  ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_right c.fixedRegs _)

/-- **A table's rows fit memory**: its `n` rows of `size` bytes lie in its chunks, apart blocks of
`CHUNK` rows each, so `size · n ≤ 2^64`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.rows_le {d : DataMem} (H : Held c s d) {j n : Nat} (hj : j < 6) {a : BitVec 64}
    (hn : RowsAt d a (tableHdr s.rh j) n) : rowBytes.getD j 0 * n ≤ 2 ^ 64 := by
  have hl : s.rh.length = 6 := H.rows.1
  have hj' : j < s.rh.length := by omega
  have hh : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hz : j < (s.rh.zip rowBytes).length := by simp [hl, rowBytes]; omega
  have e : s.rh.zip rowBytes = (s.rh.zip rowBytes).take j ++ (s.rh.zip rowBytes)[j] ::
      (s.rh.zip rowBytes).drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hz, List.take_append_drop]
  have hs : ((s.rh[j]).chunks.flatMap (·.block (rowBytes.getD j 0))).Sublist
      (rowSetBlocks s.rh) := by
    rw [rowSetBlocks_eq, e, List.flatMap_append, List.flatMap_cons, zip_get hl hj]
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_right _ _)
  have hs' := hs.trans (rowSetBlocks_sublist (c := c) s)
  have hsum := sum_le_of_disjoint (fun r hr ↦ H.disj.1 r (hs'.subset hr)) (H.disj.2.sublist hs')
  rw [hh] at hn
  obtain ⟨-, -, hlen, hch⟩ := hn
  rw [chunks_sum fun ch hch' ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch'
    exact (hch i hi).1] at hsum
  have hn : n ≤ chunkRows * (s.rh[j]).chunks.length := by
    rw [hlen]; unfold chunkRows; omega
  calc rowBytes.getD j 0 * n ≤ rowBytes.getD j 0 * (chunkRows * (s.rh[j]).chunks.length) :=
        Nat.mul_le_mul_left _ hn
    _ = _ := by ring
    _ ≤ 2 ^ 64 := hsum

/-! ## The loop's state does not read the pc -/

/-- `Held` does not read the pc. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.withPc {d : DataMem} (h : Held c s d) (n : Nat) :
    Held c { s with r := { s.r with pc := n } } d :=
  { h with }

/-- `On` does not read the pc. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.withPc (h : On c s L m) (n : Nat) :
    On c { s with r := { s.r with pc := n } } L m := by
  obtain ⟨hrsp, hal, hdf, hrt, hc, ht, hh, hs⟩ := h
  exact ⟨hrsp, hal, hdf, hrt, hc, ht, hh.withPc n, hs⟩

/-! ## The counts' bound -/

omit [Host] in
/-- **`TailOk`'s counts premise gives the bumps'**: below `maxSteps` steps, at most
`30 · steps + 1` counts leave room for two more. -/
theorem counts_room {x : Mem GPow} {steps : Nat} (h : x.counts ≤ 30 * steps + 1)
    (hs : steps < ProverAsm.Model.Execute.maxSteps) : x.counts + 2 < 2 ^ 32 := by
  have e : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  rw [e] at hs
  omega

/-! ## The addresses the row's walks form -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] [Kraken.Labels] in
theorem ofNat_succ (x : Nat) : BitVec.ofNat 64 (x + 1) = BitVec.ofNat 64 x + 1 := by
  rw [BitVec.ofNat_add]; rfl

omit [Host] [Kraken.Labels] in
theorem ofNat_24 (x : Nat) : BitVec.ofNat 64 (24 * x) = 24 * BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_mul]; rfl

omit [Host] in
/-- **The last chunk's header** (`5330`): with `kk + 1` chunks at `P`, RBX `P + 24 kk`. -/
theorem lastHdr_eval {P : BitVec 64} {kk : Nat} (hk : kk + 1 < 2 ^ 64)
    (h13 : env.regs .r13 = P) (hbx : env.regs .rbx = BitVec.ofNat 64 (kk + 1)) :
    (Sym.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))) lastHdr
      (.reg .rbx)).eval env = P + BitVec.ofNat 64 (24 * kk) := by
  have hne : BitVec.ofNat 64 (kk + 1) ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [E1.toNat_ofNat_lt hk] at this
    simp at this
  have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hbx,
      BitVec.and_self]
    simpa using hne
  show (if _ then _ else _) = _
  simp only [hc, ↓reduceIte]
  simp only [lastHdr, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbx]
  rw [ofNat_24, ofNat_succ, show BitVec.ofNat 64 18446744073709551592 = -24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The end of the chunks' headers (`endA`): `P + 24 (kk + 1)`, `24` past the last. -/
theorem endA_eval {P : BitVec 64} {kk : Nat} (h13 : env.regs .r13 = P)
    (hbp : env.regs .rbp = BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2) :
    endA.eval env = P + BitVec.ofNat 64 (24 * kk) + BitVec.ofInt 64 24 := by
  simp only [endA, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbp]
  rw [ofNat_24, ofNat_succ, show BitVec.ofInt 64 24 = 24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The row (`rowA`): the chunk's pointer `Q` plus `24` its length `r`. -/
theorem rowA_eval {Q : BitVec 64} {r : Nat} (hq : env.load 5 8 8 = Q)
    (h15 : env.regs .r15 = BitVec.ofNat 64 r) :
    rowA.eval env = Q + BitVec.ofNat 64 (24 * r) + BitVec.ofInt 64 0 := by
  simp only [rowA, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, h15]
  rw [ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- A 32-bit truncation fits four bytes. -/
theorem trunc_lt (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat < 256 ^ 4 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

end

/-! ## Addresses in the frame and the step -/

omit [Host] in
/-- A byte `b` past `R` is byte `b + 8` of region `0`. -/
theorem R_add (R : BitVec 64) (a b : Nat) (h : a = b + 8) :
    R + BitVec.ofNat 64 b = R - 8#64 + BitVec.ofNat 64 a := by
  subst h; rw [BitVec.ofNat_add]; abel

/-- A step does not read the run. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Step.withR {s s' : LS} {eb : List Region}
    {m m' : MachineData} (h : Step c s s' eb m m') (r : ProverAsm.Model.Execute.Run) :
    Step c s { s' with r := r } eb m m' :=
  ⟨h.1, h.2, h.3, h.4, h.5⟩

/-- **A byte a push writes is off a slot** below the `RowSet` (`o + 8 + n ≤ 1496`) or above it. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.rowW_not_slot {d : DataMem} (H : Held c s d)
    {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (hout : o + 8 + n ≤ 1496 ∨ 1688 ≤ o + 8)
    {p : BitVec 64} (hp : RowW c s p) : ¬ InRange (c.slot o) n p := by
  have hnwF : NoWrap (c.R - 8#64) frameBytes :=
    H.disj.1 c.frameReg (List.mem_append_left _ List.mem_cons_self)
  intro hps
  have hsr := slot_range hnwF hle hn hps
  rcases hp with hp | ⟨b, hb, hpb⟩
  · have := rows_frame (c := c) hnwF hp
    omega
  · have hpF : InRange c.frameReg.1 c.frameReg.2 p := by
      have hnw' := hnwF
      unfold NoWrap at hnw'
      show InRange (c.R - 8#64) frameBytes p
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      omega
    exact H.frame_not_block hpF ⟨b, LS.mem_blocks.2.2.2.1 hb, hpb⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
