module

public import ProverAsm.Layout.FillJob.Block.Reads

/-!
# The fills' block closures: the piece's start and end, for every table

- `start_of_pre`: from `FillBlockPre`, the piece's start is at its first cut `c`, given that region 0 is the frame
  (from the callees' return slot) and every other region is read-only, nonempty, not wrapping and made of bytes the
  claims read (`FillReads`, `Block.Reads`). The regions' well-formedness and their apartness from the outer memory
  (`OutB`) come from `FillBlockPre`.
- `tablesAt_of_pre`: the fills' read-only tables at the start.
- `frame_same`: memory at a leaf from a cut is the start's but on the piece's stack.
- `post_of`: `FillBlockPost` at the end, from what the cuts carry; the buffer, the live slots and registers being the
  table's to give.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

section
variable [Kraken.Labels] {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {t : Nat} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **The frame region does not wrap.** -/
theorem frame_noWrap (hstk : StackOk m0 S) (hS8 : 8 ≤ S) (hnw : NoWrap (rspOf m0) frameSize) :
    NoWrap (Fragment.fragBase m0) (frameSize + 8) := by
  have hfb := Fragment.fragBase_toNat (m := m0) (by have := hstk.1; omega)
  unfold NoWrap at hnw ⊢
  rw [hfb]
  have := hstk.1
  omega

/-- **The frame region and a nonempty range of the job's bytes are apart.** -/
theorem frame_apart_bytes (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S)
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hr : ∀ i < n, FillBytes kind y a tb (b + BitVec.ofNat 64 i)) :
    Apart (Fragment.fragBase m0) (frameSize + 8) b n :=
  Fragment.apart_of_disjoint (by omega) hn (frame_noWrap h.2.2.2.2.1 hS8 h.2.2.2.2.2.2.2.2.1) hnw
    fun p hf hp => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
      exact not_bytes_of_frame h hS8 hf (hr i hi)

/-- **The fills' read-only tables at the start** (`TablesAt`): `FillInv32`'s data (`TableDataAt`), mapped, not
wrapping and, bytes the claims read, apart from the stack. -/
theorem tablesAt_of_pre (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0)
    {ts : List (Label × List UInt8)}
    (hts : ∀ t ∈ ts, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
      ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables)
    (hne : ∀ t ∈ ts, t.2 ≠ []) : ProverAsm.Statement.TablesAt m0 S ts := by
  intro t ht
  have hm := hts t ht
  have hinv : FillInv32 kind y a tb m0.dmem := h.2.1
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hreg : (addrOf t.1, t.2.length) ∈ fillEnvRegions kind y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, hm, rfl⟩))
  have hnw : NoWrap (addrOf t.1) t.2.length := hinv.2.2.2.2.2.2.2.2.2.1 _ hreg
  have hR : ∀ i < t.2.length, FillReads kind y a (addrOf t.1 + BitVec.ofNat 64 i) :=
    fun i hi => .inl ⟨_, hreg, inRange_off _ hi⟩
  have hlen : 0 < t.2.length := List.length_pos_iff.mpr (hne t ht)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hstk.1
  refine ⟨hinv.2.2.2.2.2.1 t hm, fun i hi => FillInv32.isSome hinv (hR i hi), hnw,
    Fragment.apart_of_disjoint hlen (by omega) hnw
      (by unfold NoWrap ProverAsm.Statement.stackOf; rw [hsub]; have := hstk.1; have := hstk.2.1; omega)
      fun p hp hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
  exact h.2.2.2.2.2.2.1 _ (.inl hs) (.inl (fillJ_of_reads (hR i hi)))

end

/-! ## The start -/

section
variable [Host] {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {t : Nat} {m0 : MachineData}

/-- **The piece's start is at its first cut** `c`, ghosts `g` (below 18 the fixed ones): region 0 the frame region,
every other region read-only, nonempty, not wrapping, mapped, off the frame and no outer memory; the cut's registers, words, labels,
aliases, vector registers and bounds; no born region; the facts. -/
theorem start_of_preG (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (h0 : c.rs[0]? = some (17, frameSize + 8))
    (hro : ∀ r < c.rs.length, r ∉ c.ro → r = 0)
    (hrd : ∀ r b n, 0 < r → (c.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
        ¬ InFrameB m0 frameSize (b + BitVec.ofNat 64 i) ∧
        ¬ OutB S frameSize kind y a tb m0 (b + BitVec.ofNat 64 i))
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 (OutB S frameSize kind y a tb m0) H c P g ⟨m0, Host.addrOf (k + c.i)⟩ := by
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hmap : Mapped m0.dmem (rspOf m0) frameSize := h.2.2.2.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.1
  have hr0 : (c.regions g)[0]? = some (Fragment.fragBase m0, frameSize + 8) := by
    rw [Cut.regions_get, h0]
    simp only [Option.map_some, hg 17 (by decide)]
    rfl
  -- a region is the frame (`0`) or one of the others
  have hcase : ∀ r b n, (c.regions g)[r]? = some (b, n) →
      (r = 0 ∧ b = Fragment.fragBase m0 ∧ n = frameSize + 8) ∨
        (0 < r ∧ 0 < n ∧ NoWrap b n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
          ¬ InFrameB m0 frameSize (b + BitVec.ofNat 64 i) ∧
          ¬ OutB S frameSize kind y a tb m0 (b + BitVec.ofNat 64 i)) := by
    intro r b n hrb
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hrb
      exact .inl ⟨rfl, hrb.1.symm, hrb.2.symm⟩
    · exact .inr ⟨hpos, hrd r b n hpos hrb⟩
  have hwf : (c.envAt k g m0).WFRo := by
    refine ⟨fun r b n hrb => ?_, fun r b n hrb i hi => ?_, fun r r' b b' n n' hnro hne hrb hrb' => ?_⟩
    · rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, hw, -⟩
      · exact frame_noWrap hstk hS8 hnw
      · exact hw
    · rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hrd'⟩
      · exact frame_isSome hS8 hstk hnw hmap (inRange_off _ hi)
      · exact (hrd' i hi).1
    · -- the frame region is apart from every other
      obtain rfl : r = 0 := hro r (regions_lt (B := c.toCut) hrb) hnro
      rcases hcase 0 b n hrb with ⟨-, rfl, rfl⟩ | ⟨h0, -⟩
      · obtain ⟨hn, hw, hrd'⟩ := hrd r' b' n' (Nat.pos_of_ne_zero (Ne.symm hne)) hrb'
        exact Fragment.apart_of_disjoint (by omega) hn (frame_noWrap hstk hS8 hnw) hw fun p hf hp => by
          obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hw hp
          exact (hrd' i hi).2.1 hf
      · exact absurd h0 (Nat.lt_irrefl 0)
  refine start_at hg hwf hr hk hl ha hv hb (fun r b n hrb i hi => ?_) hborn hP
  rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hrd'⟩
  · exact not_outB.mpr (.inl (inRange_off _ hi))
  · exact (hrd' i hi).2.2

/-- **The piece's start is at its first cut** `c`, ghosts `g` (below 18 the fixed ones): region 0 the frame region,
every other region read-only, nonempty, not wrapping and of bytes the claims read; the cut's registers, words, labels,
aliases, vector registers and bounds; no born region; the facts. -/
theorem start_of_pre (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (h0 : c.rs[0]? = some (17, frameSize + 8))
    (hro : ∀ r < c.rs.length, r ∉ c.ro → r = 0)
    (hrd : ∀ r b n, 0 < r → (c.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, FillReads kind y a (b + BitVec.ofNat 64 i))
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 (OutB S frameSize kind y a tb m0) H c P g ⟨m0, Host.addrOf (k + c.i)⟩ :=
  start_of_preG h hS8 hg h0 hro (fun r b n hr0 hrb => by
    obtain ⟨hn, hw, hR⟩ := hrd r b n hr0 hrb
    exact ⟨hn, hw, fun i hi => ⟨FillInv32.isSome h.2.1 (hR i hi),
      fun hf => not_fillJ_of_frame h hS8 hf (fillJ_of_reads (hR i hi)), not_outB_of_fillReads (hR i hi)⟩⟩)
    hr hk hl ha hv hb hborn hP

end

/-! ## The end -/

section
variable [Kraken.Labels] {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {t : Nat} {m0 m : MachineData}

/-- **`FillBlockPost` at the end** `m`: memory changed only on the stack below RSP and in the frame region; RSP and
the direction flag; the buffer, the live slots and the registers. -/
theorem post_of (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S)
    {keep : List (Nat × Nat)} {regs : List Reg64}
    (hs : SameOutside m0.dmem m.dmem (fun q => scratch m0 S q ∨ InFrameB m0 frameSize q)) (hk : Kept m0.dmem m.dmem)
    (hrsp : rspOf m = rspOf m0) (hdf : m.df = false)
    (hbuf : BufAt m.dmem (rspOf m0 + BitVec.ofNat 64 bufOff) (blockOut kind a t))
    (hkeep : ∀ o ∈ keep, ∀ i < o.2, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o.1 + i)) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o.1 + i)))
    (hregs : ∀ r ∈ regs, reg m r = reg m0 r) :
    FillBlockPost S frameSize bufOff keep regs kind a t m0 m :=
  ⟨hrsp, hdf, hk, hbuf, hkeep, hregs, hs.mono fun _ h' => h'.elim .inl
    (inFrameB_cases hS8 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)⟩

end

end

end ProverAsm.Layout.FillJob.Block
