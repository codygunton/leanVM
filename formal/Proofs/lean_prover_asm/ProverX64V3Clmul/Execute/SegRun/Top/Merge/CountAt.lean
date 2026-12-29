module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountTab
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvGrow
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailWalksDef

/-!
# `merge`'s counts in `segments::run` (x86-64): the states of the scan

- `CountCtx`, `CountObj`: what the scan keeps, and the objects it changes;
- `CountSt`: the events' state with the overlay's table (`CountF`) at a cut; `CountSt.leaf`: from a leaf that writes
  scratch words only, `CountSt.join` and `CountSt.window` with the next cut's template;
- `ItemsPut`: the counts of the buckets passed are put;
- `CountScan`, `CountBkt`: the iterator in the registers (`R14` the items left, `RBP` the group's mask, `R15` its
  buckets' end, `R12` the next group), as the delta scan's (`DScan`) with nothing to check.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Over inRange putCount)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits)

@[expose] public section

/-- What the scan keeps: the merge of output `j` at `o`, its overlay's table `T` at `ctrl`, the map `ov` it holds and
the next segment's first frame `held`. -/
structure CountCtx where
  s : WalkState GPow
  t : WalkState GPow
  yp : WalkState GPow
  p : Prediction Arg
  n : Nat
  j : Nat
  es' : List ProverAsm.Model.Trace.Emit
  own : List Region
  ab : List Region
  it : BitVec 64
  o : BitVec 64
  ctrl : BitVec 64
  T : ProverAsm.Model.Segments.RawTable Over
  ov : Nat → Option Over
  held : Nat × Nat

/-- What `Mem::grow` changes: the objects' blocks, the runtime, `TABLE`, the memory. -/
structure CountObj where
  bl : List Region
  σ : RtState
  tb : Option GPowHdr
  m : Mem GPow

/-- The full buckets of the scan's table. -/
abbrev CountCtx.items (x : CountCtx) : List Nat := (oview x.T).fullList

/-- **The scan's state at the cut `A`.** -/
structure CountSt [ObPin] [Host] (c : Ctx) (x : CountCtx) (A : Cut2) (q : CountObj) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  base : BaseG c x.it g
  o45 : g 45 = x.o
  ev : EvAt c A.i x.s x.t x.yp x.p x.n x.j x.es' q.bl x.own x.ab q.σ q.tb [] q.m st
  h176 : WordAt st.data.dmem (c.R + 176#64) 8 x.o.toNat
  tab : CountF c x.p x.n x.j x.yp x.own st.data.dmem x.o x.ctrl x.T x.ov x.held
  at2 : At2 c.k c.m0 Serial.frameSize (Out c) NoH A (fun _ _ ↦ True) g st c.rel

/-- **The counts of the first `v` full buckets are put** in `m`. -/
def ItemsPut (x : CountCtx) (m : Mem GPow) (v : Nat) : Prop :=
  ∀ y ∈ x.items.take v, putCount (inRange x.held) x.ov m (x.T.key y) = m

/-- The iterator's ghosts (`DScan`, `DBkt`) from the scan's registers, in group `G`. -/
def countG (ctrl : BitVec 64) (G : Nat) (md : MachineData) : Nat → BitVec 64
  | 80 => reg md .r14
  | 81 => reg md .rbp
  | 82 => reg md .r15
  | 83 => reg md .r12
  | 84 => -BitVec.ofNat 64 (48 * tz (reg md .rbp))
  | 46 => ctrl - BitVec.ofNat 64 (48 * (16 * G + tz (reg md .rbp) + 1))
  | _ => 0#64

/-- A memory for the delta scan's check, which is of no cell here. -/
@[irreducible] def noMem : Mem GPow := Mem.new (GPow.new 0)

/-- Every cell, as the range the delta scan's check skips. -/
@[irreducible] def allCells : Nat × Nat := (0, 2 ^ 32)

/-- **The scan in group `G` from bit `j0`**, `v` full buckets passed and one left. The delta scan's check is of no cell
here. -/
abbrev CountScan (x : CountCtx) (md : MachineData) (G j0 v : Nat) : Prop :=
  DScan x.T noMem allCells x.ctrl (countG x.ctrl G md) G j0 v

/-- **The scan at the full bucket `y`**, the first of the mask. -/
structure CountBkt (x : CountCtx) (md : MachineData) (G j0 v y : Nat) : Prop where
  scan : CountScan x md G j0 v
  nz : (reg md .rbp).toNat % 2 ^ 16 ≠ 0
  idx : y = 16 * G + tz (reg md .rbp)

/-- The scan's registers are the same. -/
def SameScan (md md' : MachineData) : Prop :=
  reg md' .r14 = reg md .r14 ∧ reg md' .rbp = reg md .rbp ∧ reg md' .r15 = reg md .r15 ∧
    reg md' .r12 = reg md .r12

/-- The scan's registers after an item. -/
def NextItem (md md' : MachineData) : Prop :=
  reg md' .r14 = reg md .r14 - BitVec.ofNat 64 1 ∧
    reg md' .rbp = BinOp.apply .and .W32 (reg md .rbp) (BinOp.apply .sub .W32 (reg md .rbp) (BitVec.ofNat 64 1)) ∧
    reg md' .r15 = reg md .r15 ∧ reg md' .r12 = reg md .r12

end

public section

/-! ## The iterator -/

section
variable {x : CountCtx} {md md' : MachineData} {G j0 v y : Nat}

theorem allCells_in {k : Nat} (h : k < 2 ^ 32) : inRange allCells k = true := by
  unfold allCells
  exact inRange_iff.mpr ⟨Nat.zero_le _, h⟩

theorem CountScan.keep (h : CountScan x md G j0 v) (hs : SameScan md md') : CountScan x md' G j0 v :=
  DScan.congr h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

theorem CountBkt.keep (h : CountBkt x md G j0 v y) (hs : SameScan md md') : CountBkt x md' G j0 v y :=
  ⟨h.scan.keep hs, by rw [hs.2.1]; exact h.nz, by rw [hs.2.1]; exact h.idx⟩

theorem CountBkt.bkt (h : CountBkt x md G j0 v y) : DBkt x.ctrl (countG x.ctrl G md) G y := by
  obtain ⟨-, hnz, rfl⟩ := h
  exact ⟨hnz, rfl, rfl, rfl⟩

/-- **The bucket**: the `v`-th full one. -/
theorem CountBkt.facts (h : CountBkt x md G j0 v y) :
    x.items[v]? = some y ∧ y ≤ x.T.mask ∧ (x.T.ctrl y).toNat < 0x80 := by
  obtain ⟨h1, h2, h3, -⟩ := h.bkt.facts h.scan
  exact ⟨h1, h2, h3⟩

/-- **Past a bucket**, one still left. -/
theorem CountBkt.pass (h : CountBkt x md G j0 v y) (hk : x.T.key y < 2 ^ 32) (hn : NextItem md md')
    (hmore : v + 1 < x.items.length) : CountScan x md' G (tz (reg md .rbp) + 1) (v + 1) := by
  -- the ghosts are given: the unifier must not guess them from the mask's lowest bit
  have h1 := DScan.pass (g := countG x.ctrl G md) (g' := countG x.ctrl G md') h.scan h.bkt
    (fun h0 ↦ absurd (h0.symm.trans (allCells_in hk)) Bool.false_ne_true) hmore hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  exact h1

/-- One more bucket put. -/
theorem ItemsPut.succ {m : Mem GPow} (h : ItemsPut x m v) (hy : x.items[v]? = some y)
    (hp : putCount (inRange x.held) x.ov m (x.T.key y) = m) : ItemsPut x m (v + 1) := fun z hz ↦ by
  rw [List.take_add_one, hy, Option.toList_some] at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h z hz
  · rw [List.mem_singleton.mp hz]
    exact hp

/-- **One more bucket put by its count's store.** -/
theorem ItemsPut.put {m : Mem GPow} (h : ItemsPut x m v) (hy : x.items[v]? = some y) :
    ItemsPut x (putCount (inRange x.held) x.ov m (x.T.key y)) (v + 1) :=
  ItemsPut.succ (fun z hz ↦ putCount_keep (h z hz) _) hy (putCount_idem _ _)

variable [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {S : SState}

theorem scanKept_same (hm : Match (A.envAt k g md) S md') (h : scanKept S = true) : SameScan md md' := by
  unfold scanKept at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨hm.regs _ _ h1, hm.regs _ _ h2, hm.regs _ _ h3, hm.regs _ _ h4⟩

theorem itemKept_next (hm : Match (A.envAt k g md) S md') (h : itemKept S = true) : NextItem md md' := by
  unfold itemKept at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨(hm.regs _ _ h1).trans (sub_apply64 _ _), hm.regs _ _ h2, hm.regs _ _ h3, hm.regs _ _ h4⟩

omit [Host] in
/-- A leaf without writes. -/
theorem writes_nil (h : S.mem = []) {lim : List (Nat × Nat × Nat)} : writesWithin S lim = true := by
  unfold writesWithin
  rw [h]
  rfl

omit [Host] in
/-- More ranges. -/
theorem writes_mono {l l' : List (Nat × Nat × Nat)} (h : writesWithin S l = true) (hl : l ⊆ l') :
    writesWithin S l' = true := by
  unfold writesWithin at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp (h w hw)
  exact List.any_eq_true.mpr ⟨p, hl hp, hp'⟩

end

/-! ## The state across a leaf -/

variable [Host] {c : Ctx} {x : CountCtx} {A B : Cut2} {q : CountObj} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {S : SState}

/-- The template's frame region. -/
theorem CountSt.reg0 [ObPin] (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by
  rw [regions_of h.base hrs]
  rfl

/-- The frame's words off the scratch words across a leaf that writes scratch words only. -/
theorem CountSt.frame [ObPin] (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) : FrameE c st.data.dmem st'.data.dmem :=
  leaf_frame h.at2 (h.reg0 hrs) (h.ev.env.objs.1.1 (c.R - 8#64, 2456) (by simp)) hm hw

/-- **The table's facts across the leaf.** -/
theorem CountSt.tabLeaf [ObPin] (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) :
    CountF c x.p x.n x.j x.yp x.own st'.data.dmem x.o x.ctrl x.T x.ov x.held := by
  have hso := h.ev.env.base.sofar
  have hf := h.frame hrs hm hw
  have hsafe : ∀ {p}, ¬ scratchRet c.m0 (c.S + segRunFrame) p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun {p} hp ↦ hm.sameOutside_within h.at2.wf hw p fun hw' ↦ hp (scratchRet_of_scratch (frameLim_scratch hso
      (show (A.envAt c.k g st.data).regions[0]? = _ from h.reg0 hrs) (by decide) hw'))
  exact h.tab.agree (h.ev.slot_own h.h176)
    (fun p ⟨r, hr, hin⟩ ↦ hsafe (hso.live_safe (h.ev.env.ownLive r (List.mem_append_left _ hr)).1 hin).2)
    (fun p hp ↦ hsafe (h.ev.env.env.1.kit_safe (.inl hp)).2) (hf 160 4 (by decide)) (hf 36 4 (by decide))

/-- **The state at the next cut** `B`, from a leaf that writes scratch words only and `B`'s template. -/
theorem CountSt.leaf [ObPin] (hL : Layout c) (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hB : B = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hg' : BaseG c x.it g')
    (h45 : g' 45 = x.o) (hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH B (fun _ _ ↦ True) g' st' c.rel) :
    CountSt c x B q g' st' := by
  have he := h.ev.leaf hL h.at2 (h.reg0 hrs) hm hw
  subst hB
  exact {
    base := hg'
    o45 := h45
    ev := he.atPc rfl (base_of_at2 hA' rfl hL (hm.df.trans h.ev.env.base.df) he.env.base.sofar)
    h176 := (h.frame hrs hm hw).word h.h176 (by decide)
    tab := h.tabLeaf hrs hm hw
    at2 := hA' }

/-- **To a join** (`evJ`), which has no window. -/
theorem CountSt.join [ObPin] (hL : Layout c) (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} (hpc : st'.pc = Host.addrOf (c.k + i))
    (hok : edgeOk2 [] A (evJ i) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [] [] A (evJ i)) = true) :
    CountSt c x (evJ i) q (gOf [] (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c x.it (gOf [] (A.envAt c.k g st.data)) :=
    h.base.of_gOf (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl
  have hr0 : ((evJ i).envAt c.k (gOf [] (A.envAt c.k g st.data)) st'.data).regions[0]? =
      some (c.R - 8#64, 2456) := by
    show ((evJ i).regions _)[0]? = _
    rw [regions_of hg' (C := evJ i) (rest := [outR]) rfl]
    rfl
  refine h.leaf hL hrs hm hw (B := evJ i) rfl hg' h.o45 ?_
  refine win_next (B := evJ i) hL h.base h.at2 hm (rest := []) (ro := []) (al := []) (bd := evAligned) rfl rfl rfl rfl
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hpc (σ := [])
    (fun q hq ↦ absurd hq List.not_mem_nil) hok hcov ?_ (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (evAligned_ok hL hg' hr0) trivial
  show WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat
  rw [h.o45]
  exact (h.frame hrs hm hw).word h.h176 (by decide)

/-- **To a cut with one read-only window** of `sz` bytes (ghost `46`), its alias `a`. -/
theorem CountSt.window [ObPin] (hL : Layout c) (h : CountSt c x A q g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hB : B = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) {sz : Nat} {a : Sym} {off : Int}
    {bd : List (Sym × Nat)} (hBr : B.rs = Serial.baseRs ++ [outR, (46, sz)]) (hro : B.ro = Serial.baseRo ++ [14])
    (hal : B.aliases = [outAl, (a, 14, off)]) (hbd : B.bounds = Serial.spillAligned ++ bd) (hborn : 14 ∈ B.born)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (hW : WinOk c st'.data.dmem x.o (gOf σ (A.envAt c.k g st.data) 46) sz)
    (ha : a.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      gOf σ (A.envAt c.k g st.data) 46 + BitVec.ofInt 64 off)
    (hbds : BaseG c x.it (gOf σ (A.envAt c.k g st.data)) → ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2) :
    CountSt c x B q (gOf σ (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c x.it (gOf σ (A.envAt c.k g st.data)) := h.base.of_gOf hσ fun _ ↦ rfl
  have hb14 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 = gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := sz) (show (B.regions _)[14]? = _ by rw [regions_of hg' hBr]; rfl)
  refine h.leaf hL hrs hm hw hB hg' (e45.trans h.o45) ?_
  refine win_next (B := B) hL h.base h.at2 hm (rest := [(46, sz)]) (ro := [14]) (al := [(a, 14, off)]) (bd := bd)
    hBr hro hal hbd (fun i hi ↦ ?_) (fun i hi ↦ ?_) hpc hσ hok hcov ?_ (fun q hq ↦ ?_) (fun q hq ↦ ?_) (hbds hg')
    trivial
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact List.mem_singleton_self _
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact hborn
  · rw [e45, h.o45]
    exact (h.frame hrs hm hw).word h.h176 (by decide)
  · obtain rfl := List.mem_singleton.mp hq
    rw [e45, h.o45]
    exact hW
  · obtain rfl := List.mem_singleton.mp hq
    show a.eval _ = Env.base _ 14 + _
    rw [hb14]
    exact ha

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
