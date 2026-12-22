module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row pushed into the last chunk

From `5330` (the `Drow` table's `n` rows not a multiple of `CHUNK`: the last chunk has room), the
walks `w5330`, `w5335`, `w5340` push the step's row in place and reach the back edge `5720`
(`push_inChunk`, `TailPost`). The last chunk is never full there (`n % CHUNK < CHUNK`), so
`grow_one<Drow>` (5339) is excluded.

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

/-! ## The push into the last chunk -/

/-- **The push into the last chunk** (`5330`): the `Drow` table's `n` rows not a multiple of
`CHUNK`, R13 its chunks' pointer, RBX their count, the loop after the bumps (`Bumped`): the last
chunk's header, its length below `CHUNK` (no `grow_one`), the row's six `u32`s, the chunk's length
and the row count one more, in place; the back edge `5720` (`TailPost`). -/
theorem push_inChunk (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {s s' : LS}
    {a2 a3 : Nat} (hb : Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m) {n : Nat}
    (hn : RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n) (hmod : n % chunkRows ≠ 0)
    (h13 : reg m .r13 = (tableHdr s0.rh 3).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh 3).chunks.length)
    {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) :
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨m, Host.addrOf (k + 5330)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode) with he
  have hon := hb.run.on
  have H := hon.held
  obtain ⟨hr, hks, hes, hrh, -⟩ := hb.same
  rw [← hrh] at hn h13 hbx
  set T := tableHdr s'.rh 3 with hT
  have hl : s'.rh.length = 6 := H.rows.1
  have hT3 : T = s'.rh[3] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hl]
  have hbound : 24 * n ≤ 2 ^ 64 := H.rows_le (j := 3) (by decide) hn
  have hn0 := hn
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  set kk := n / chunkRows with hkk
  have hlenk : T.chunks.length = kk + 1 := by rw [hlen, hkk]; unfold chunkRows at *; omega
  have hkl : kk < T.chunks.length := by omega
  obtain ⟨hcapk, hhdrk⟩ := hch kk hkl
  set ch := T.chunks[kk] with hchdef
  have hmin : min chunkRows (n - chunkRows * kk) = n % chunkRows := by
    rw [hkk]; unfold chunkRows at *; omega
  rw [hmin] at hhdrk
  have hocap : kk + 1 ≤ T.outer.cap.toNat := hlenk ▸ hout.2.2.2
  have hoc0 : T.outer.cap ≠ 0 := fun h0 ↦ by simp [h0] at hocap
  have hcc0 : ch.cap ≠ 0 := fun h0 ↦ by simp [h0, chunkRows] at hcapk
  have hk64 : kk + 1 < 2 ^ 64 := by rw [hkk]; unfold chunkRows; omega
  have hr16 : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  -- The chunks' `Vec`'s block `O` and the last chunk's `C`, blocks of the loop.
  set O : Region := (T.outer.ptr, 24 * T.outer.cap.toNat) with hO
  set C : Region := (ch.ptr, 24 * ch.cap.toNat) with hC
  have hOx : O ∈ (s'.rh[3]).outer.block 24 := by
    rw [← hT3]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s'.rh[3]).chunks.flatMap (·.block (rowBytes.getD 3 0)) := by
    rw [← hT3]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by simp only [VecHdr.block, hcc0, ite_false, hC, List.mem_singleton]; rfl⟩
  have hOr : O ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 3) (by decide) (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 3) (by decide) (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s'.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (rowSetBlocks_sublist s')
  have hOC : Apart O.1 O.2 C.1 C.2 :=
    rowSet_apart hl hrpw (i := 3) (j := 3) (by decide) (by decide) hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s'.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  -- The last chunk's header `hdr` in `O`, the row `row` in `C`.
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 24 * (n % chunkRows) + 24 ≤ C.2 := by simp only [hC]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 24 := sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 24 := sub_apart hliveO.2.2 hleO (by decide)
    (sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  -- `5330`: the last chunk's header.
  have hwf0 : (c.env m [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm0 : Match (c.env m [] [] 0) sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmem1, hrsp1, hbx1, hbp1, h13a, -, -⟩ := l5330
  refine walk_then hpl w5330 hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hrun1 := hb.run.same h0 hd1 (rsp_R hm1 hrsp1) hm1.df
  have hon1 := hrun1.on
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdr_eval hk64 h13 (by rw [← hlenk]; exact hbx))
  have hrbp1 : reg st1.data .rbp =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    have hx : (c.env m [] [] 0).regs .rbx = BitVec.ofNat 64 (kk + 1) := by rw [← hlenk]; exact hbx
    refine (hm1.regs .rbp _ hbp1).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have h13_1 : reg st1.data .r13 = T.outer.ptr := (reg_kept hm1 h13a).trans h13
  -- `5335`: the last chunk's length against its capacity.
  set env1 := c.env st1.data [(hdr, 24)] [] (Host.addrOf (k + 5340)).toBitVec with henv1
  have hwf1 : env1.WFRo := hon1.env_wf
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact ⟨by rw [hd1]; exact sub_mapped hliveO.2.1 hleO, hnwH⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hm1' : Match env1 s5335 st1.data := hon1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show endA.eval env1 = env1.base 5 + BitVec.ofInt 64 24
      rw [hb5]; exact endA_eval h13_1 hrbp1)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 (n % chunkRows) := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hhdrk.2.2.1
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1, ← hcapk]; simpa using hhdrk.1
  have hne5 : (SBool.not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))).eval env1 = true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  obtain ⟨hmem2, hrsp2, h15b, hbxb, h13b, hbpb, -, -⟩ := l5335
  refine walk_then hpl w5335 hwf1 ⟨trivial, rfl, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- `5340`: the row.
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf1 hmem2
  have hrun2 := hrun1.same h0 hd2 (rsp_R hm2 hrsp2) hm2.df
  have hon2 := hrun2.on
  have hdm : st2.data.dmem = m.dmem := hd2.trans hd1
  set env2 := c.env st2.data [(hdr, 24), (row, 24)] [] 0 with henv2
  have hwf2 : env2.WFRo := hon2.env_wf
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [hdm]; exact sub_mapped hliveO.2.1 hleO, hnwH⟩
      · exact ⟨by rw [hdm]; exact sub_mapped hliveC.2.1 hleC, hnwR⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr)
      · exact sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
      · subst he; subst he'; exact hHR
      · subst he; subst he'; exact hHR.symm)
  have hb5' : env2.base 5 = hdr := E1.env_base5
  have hb6' : env2.base 6 = row :=
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (row, 24)])[6]? = some (row, 24) from rfl)
  have h13_2 : reg st2.data .r13 = T.outer.ptr := (reg_kept hm2 h13b).trans h13_1
  have hrbp2 := (reg_kept hm2 hbpb).trans hrbp1
  have hrbx2 : reg st2.data .rbx = hdr := by
    refine (hm2.regs .rbx _ hbxb).trans ?_
    show env1.base 5 + BitVec.ofInt 64 0 = hdr
    rw [hb5]; simp
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 (n % chunkRows) :=
    (hm2.regs .r15 _ h15b).trans hlen5
  have hptr6 : env2.load 5 8 8 = ch.ptr := by
    rw [E1.load_of_wordAt (v := ch.ptr.toNat) (by
      rw [hb5']; show WordAt st2.data.dmem _ _ _; rw [hdm]; exact hhdrk.2.1)]
    simp
  have hm2' : Match env2 s5340 st2.data := hon2.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st2.data .rbx = env2.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx2]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show endA.eval env2 = env2.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endA_eval h13_2 hrbp2
      · show rowA.eval env2 = env2.base 6 + BitVec.ofInt 64 0
        rw [hb6']; exact rowA_eval hptr6 hr15)
  obtain ⟨hw3, hrsp3, hrdi3, hwc, hwl, hw0, hw4, hw8, hw12, hw16, hw20⟩ := l5340
  refine walk_then hpl w5340 hwf2 ⟨trivial, trivial⟩ hpc2 hm2'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  -- The row's words.
  have H2 := hon2.held
  have hit := hrun2.iter
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon2.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hrows : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := R_add c.R 1496 1488 rfl
  have hrows96 : c.rows + BitVec.ofNat 64 (32 * 3) = c.slot 1584 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  have hA1 : c.rows + BitVec.ofNat 64 (32 * 3) + 24#64 = c.R - 8#64 + BitVec.ofNat 64 1616 := by
    rw [hrows96]; exact c.slot_add 1584 24
  have hA1r : c.R - 8#64 + BitVec.ofNat 64 1616 = c.rows + BitVec.ofNat 64 120 := by
    rw [hrows, BitVec.add_assoc]; rfl
  have hb0r : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env2.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env2.regions[6]? = some (row, 24) := rfl
  have hn1 : n + 1 < 2 ^ 64 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hmod (by rw [h]; rfl)
    exact Nat.lt_of_lt_of_le (by omega : n + 1 < 24 * n) hbound
  have hcnt8 : WordAt st2.data.dmem (c.slot 1608) 8 n := by
    rw [hdm, show (1608 : Nat) = 1584 + 24 from rfl, c.slot_shift]; exact hn24
  have hcntv : (Sym.bin .add .W64 (.load 0 1616 8) (.lit 1)).eval env2 = BitVec.ofNat 64 (n + 1) := by
    have hl : env2.load 0 1616 8 = BitVec.ofNat 64 n := slot_load (o := 1608) hcnt8
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1616) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := 1616) (n := 8) (by decide) hwc
      (by rw [hcntv, E1.toNat_ofNat_lt hn1]; exact hn1)
    rwa [hcntv, E1.toNat_ofNat_lt hn1] at this
  have hr15' : env2.regs .r15 = BitVec.ofNat 64 (n % chunkRows) := hr15
  have hlv : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env2 =
      BitVec.ofNat 64 (n % chunkRows + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr15']
    rw [BitVec.ofNat_add]
  have hl64 : n % chunkRows + 1 < 2 ^ 64 := by unfold chunkRows at *; omega
  have hclenW : WordAt st3.data.dmem (hdr + 16#64) 8 (n % chunkRows + 1) := by
    have := wordAt_of_write hm3 hb5r (o := 16) (n := 8) (by decide) hwl
      (by rw [hlv, E1.toNat_ofNat_lt hl64]; exact hl64)
    rwa [hlv, E1.toNat_ofNat_lt hl64] at this
  -- The row's fields: the pc, `fp`, and the counts the code computes.
  obtain ⟨i1, i2, i3, i4, hI⟩ : ∃ a b c' d', ProverAsm.Model.Trace.insAt c.prog s0.r.pc =
      .deref a b c' d' := by
    revert hins
    cases ProverAsm.Model.Trace.insAt c.prog s0.r.pc <;> simp [OpIns]
  have hEins : e.ins = .deref i1 i2 i3 i4 := by rw [he]; simp only [emitOf]; exact hI
  have hpc32 : s0.r.pc < 2 ^ 32 := E1.wordAt_lt hit.1
  have hfpW : WordAt st2.data.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H2.fp
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt hfpW
  have hepc : e.pc.toNat = s0.r.pc := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hpc32
  have hefp : e.fp.toNat = s0.r.fp := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hfp32
  have hv0 : (Sym.load 0 28 4).eval env2 = BitVec.ofNat 64 s0.r.pc := slot_load (o := 20) hit.1
  have hv4 : (Sym.load 0 100 4).eval env2 = BitVec.ofNat 64 s0.r.fp := slot_load (o := 92) hfpW
  let v8 : Sym := .un .trunc .W32 (.load 0 728 8)
  let v12 : Sym := .un .trunc .W32 (.reg .r14)
  let v16 : Sym := .un .trunc .W32 (.reg .r12)
  let v20 : Sym := .un .trunc .W32 (.load 0 1272 8)
  let cs : List Nat := [(v8.eval env2).toNat, (v12.eval env2).toNat, (v16.eval env2).toNat]
  let br : Nat := (v20.eval env2).toNat
  have hrf : rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0),
      (12, 4, cs.getD 1 0), (16, 4, cs.getD 2 0), (20, 4, br)] := by
    simp only [rowFields, hEins]; rfl
  have hra : rowAddr T (rowBytes.getD 3 0) n = row := by
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have hfs : ∀ f ∈ rowFields e cs br, WordAt st3.data.dmem
      (rowAddr T (rowBytes.getD 3 0) n + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hrf, hra]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · have := wordAt_of_write hm3 hb6r (o := 0) (n := 4) (by decide) (fun i hi ↦ by rw [Nat.zero_add]; exact hw0 i hi)
        (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
      rwa [hv0, E1.toNat_ofNat_lt (by omega), ← hepc] at this
    · have := wordAt_of_write hm3 hb6r (o := 4) (n := 4) (by decide) hw4
        (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
      rwa [hv4, E1.toNat_ofNat_lt (by omega), ← hefp] at this
    · exact wordAt_of_write hm3 hb6r (o := 8) (n := 4) (by decide) hw8 (trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 12) (n := 4) (by decide) hw12 (trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 16) (n := 4) (by decide) hw16 (trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 20) (n := 4) (by decide) hw20 (trunc_lt _)
  -- What the leaf wrote: the row count, the chunk's length, the row.
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 := hm3.sameOutside_within hwf2 hw3
  have hin3 : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, 1616, 1624), (5, 16, 24), (6, 0, 24)] p →
      InRange (c.R - 8#64 + BitVec.ofNat 64 1616) 8 p ∨ InRange (hdr + 16#64) 8 p ∨
        InRange row 24 p := by
    rintro p ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at h1 h2
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ((inRange_off_iff hnwF (by decide)).2 ⟨h1, by omega⟩)
    · rw [hb5r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inl ((inRange_off_iff hnwH (by decide)).2 ⟨h1, by omega⟩))
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inr ((inRange_nw_iff hnwR).2 ⟨by omega, by omega⟩))
  have hW : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, 1616, 1624), (5, 16, 24), (6, 0, 24)] p → RowW c s' p := by
    intro p hw
    rcases hin3 p hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 120) (N := 8) (M := 192) (by decide) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 24 * (n % chunkRows)) (N := 24) hleC h⟩
  have hreg : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, 1616, 1624), (5, 16, 24), (6, 0, 24)] p → InRegions (s'.regions c) p := by
    intro p hw
    rcases hW p hw with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, (rows_frame (c := c) hnwF hp).1⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb), hpb⟩
  -- The push, in place.
  have hRB : ∀ bl ∈ rowSetBlocks s'.rh, Apart c.rows 192 bl.1 bl.2 := fun bl hbl ↦ by
    rw [hrows]; exact sub_apart hnwF (by decide) (by decide) (hfixB hbl _ hF).symm
  have hdisj : Disjoint ((c.rows, 192) :: rowSetBlocks s'.rh) := by
    refine ⟨fun r hr ↦ ?_, List.Pairwise.cons hRB (H2.disj.2.sublist (rowSetBlocks_sublist s'))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · show NoWrap c.rows 192
      rw [hrows]; exact sub_noWrap hnwF (by decide) (by decide)
    · exact H2.disj.1 r ((rowSetBlocks_sublist s').subset hr)
  have hrp : RowPushed st2.data.dmem st3.data.dmem c.rows s'.rh s'.rh 3 (rowFields e cs br) :=
    RowPushed.of_inChunk H2.rows (by decide) (by rw [hrows96, hdm]; exact hn0) hmod hdisj
      (by rw [hA1]; exact hcntW) hclenW hfs
      fun p h1 h2 h3 ↦ hs3 p fun hw ↦ by
        rcases hin3 p hw with h | h | h
        · exact h1 (by rw [hA1]; exact h)
        · exact h2 h
        · exact h3 (by rw [hra]; exact h)
  have hrps : RowsPushed st2.data.dmem st3.data.dmem c.rows s'.rh s'.rh e :=
    ⟨cs, br, by rw [hEins]; rfl, by rw [hEins]; exact hrp⟩
  have hon3 := hon2.of_rows (rsp_R hm3 hrsp3) (hm3.df.trans hon2.df) hk3 hs3
    (fun p hw ↦ .inr (hW p hw)) hrps rfl
  have hst3 : Step c s' { s' with es := s'.es ++ [e], rh := s'.rh } [] st2.data st3.data :=
    Step.of_rows hon2 hk3 hs3 hreg rfl
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = st2.data.dmem.get? p := fun p hp ↦
    hs3 p fun hw ↦ (H2.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hrun2.keeps p hp),
    { s' with es := s'.es ++ [e], rh := s'.rh, r := { s'.r with pc := s0.r.pc + 1 } },
    hon3.withPc (s0.r.pc + 1),
    (Step.trans h0 hon2 hrun2.step hst3).withR { s'.r with pc := s0.r.pc + 1 },
    hb.mem, by rw [hr], hks, by rw [hes],
    (hm3.regs .rdi _ hrdi3).trans hv0,
    wordAt_keep hit.2.2.2.1 fun p hp ↦ hs3 p fun hw ↦
      H2.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp⟩)


end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
