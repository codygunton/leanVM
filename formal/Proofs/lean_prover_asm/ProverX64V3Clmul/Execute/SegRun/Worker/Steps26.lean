module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps25

/-!
# The segment worker (x86-64): the streams' copy (nodes 26, 27)

`mallocS_step`: after the streams' `malloc`, a stop on a null pointer, else the copy's loop from
stream `0` (`copyS`). `copyS_step`: stream `i` copied with `next = start(a).cursors[i]`, then the
next stream or the copy's end (`cntS`, `StreamsDone`).

`copyS` has three windows, new at each edge into it (`fresh_copy`): the run's stream `i` (region
16, read-only), its copy (17, in the copy's block, born) and the cursor (18, in `start(a)`'s
block, read-only and born). `CopyWin` gives their bases.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The windows' bases -/

/-- `x + (24 + y) - 24`, as the copy's windows' ghosts compute it. -/
theorem add24_sub (x y : BitVec 64) :
    x + (BitVec.ofNat 64 24 + y) + BitVec.ofNat 64 18446744073709551592 = x + y := by
  rw [BitVec.add_comm (BitVec.ofNat 64 24) y, ← BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 18446744073709551592 = 0#64 from rfl,
    BitVec.add_zero]

/-- A base `24` below an alias's value. -/
theorem sub24 {b L : BitVec 64} (h : L = b + BitVec.ofInt 64 24) :
    b = L + BitVec.ofNat 64 18446744073709551592 := by
  rw [h, BitVec.add_assoc,
    show BitVec.ofInt 64 24 + BitVec.ofNat 64 18446744073709551592 = 0#64 from rfl, BitVec.add_zero]

/-- `x + y + 24`, as the copy's windows' aliases read. -/
theorem add24 (x y : BitVec 64) : x + y + BitVec.ofInt 64 24 = x + (BitVec.ofNat 64 24 + y) := by
  rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc,
    BitVec.add_comm y]

theorem mul_lit (y : BitVec 64) (n : Nat) :
    y * BitVec.ofNat 64 n = BitVec.ofNat 64 (n * y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mul_mod_mod]

/-- **The copy's windows at stream `i` (ghost 131)**: the run's stream (ghost 144), its copy in the
block at ghost 121 (145), the cursor in `start(a)`'s block (146). -/
structure CopyWin {T : Type} (c : Call T) (g : Nat → BitVec 64) : Prop where
  s : g 144 = c.hs.ptr + BitVec.ofNat 64 (40 * (g 131).toNat)
  w : g 145 = g 121 + BitVec.ofNat 64 (40 * (g 131).toNat)
  k : g 146 = g 41 + BitVec.ofNat 64 (8 * (g 131).toNat)

section
variable {T : Type} [Host] {c : Call T}

/-- **The windows' ghosts an edge gives** (`cpWin i`), the stream `i`'s. -/
theorem copyW_of {E : Env} {i : Sym} {g' : Nat → BitVec 64}
    (h : ∀ j ∈ [131, 144, 145, 146], g' j = (sv ((131, i) :: cpWin i) j).eval E)
    (h130 : E.vars 130 = c.hs.ptr) (h121 : g' 121 = E.vars 121) (h41 : g' 41 = E.vars 41) :
    CopyWin c g' := by
  have e131 : g' 131 = i.eval E := h 131 (by simp)
  have ev : ∀ x, (Sym.bin .add .W64 (.bin .add .W64 x (.bin .add .W64 (.lit 24)
      (.bin .mul .W64 i (.lit 40)))) (.lit 18446744073709551592)).eval E =
      x.eval E + BitVec.ofNat 64 (40 * (i.eval E).toNat) := fun x ↦ by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [add24_sub, mul_lit]
  refine ⟨?_, ?_, ?_⟩
  · rw [h 144 (by simp), e131]
    exact (ev (.var 130)).trans (by rw [show (Sym.var 130).eval E = E.vars 130 from rfl, h130])
  · rw [h 145 (by simp), e131, h121]
    exact ev (.var 121)
  · rw [h 146 (by simp), e131, h41]
    show (Sym.bin .add .W64 (.var 41) (.bin .mul .W64 i (.lit 8))).eval E = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [mul_lit]

omit [Host] in
theorem copyS_get16 (g : Nat → BitVec 64) : (copyS.regions g)[16]? = some (g 144, 40) := rfl
omit [Host] in
theorem copyS_get17 (g : Nat → BitVec 64) : (copyS.regions g)[17]? = some (g 145, 40) := rfl
omit [Host] in
theorem copyS_get18 (g : Nat → BitVec 64) : (copyS.regions g)[18]? = some (g 146, 8) := rfl
omit [Host] in
theorem copyS_take16 : copyS.rs.take 16 = segRs := rfl

/-- **`copyS`'s aliases hold** at ghosts `g` with `CopyWin`. -/
theorem aliases_copy {g : Nat → BitVec 64} {cc : Nat} (hg : Ghosts c g cc) (hw : CopyWin c g)
    (h130 : g 130 = c.hs.ptr) {env : Env} (hb : ∀ r, r < 19 → env.regions[r]? = (copyS.regions g)[r]?)
    (hv : ∀ j, env.vars j = g j) :
    ∀ q ∈ copyS.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have b : ∀ r x n, r < 19 → (copyS.regions g)[r]? = some (x, n) → env.base r = x :=
    fun r x n hr h ↦ Env.base_eq ((hb r hr).trans h)
  intro q hq
  simp only [copyS, List.mem_cons, List.not_mem_nil, or_false] at hq
  have i40 : (env.vars 131) * BitVec.ofNat 64 40 = BitVec.ofNat 64 (40 * (g 131).toNat) := by
    rw [mul_lit, hv]
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact seg_aliases hg (segRs_get10 copyS_take16 g ▸ hb 10 (by decide))
      (segRs_get15 copyS_take16 g ▸ hb 15 (by decide)) hv _ (by simp [segAl])
  · exact seg_aliases hg (segRs_get10 copyS_take16 g ▸ hb 10 (by decide))
      (segRs_get15 copyS_take16 g ▸ hb 15 (by decide)) hv _ (by simp [segAl])
  · exact seg_aliases hg (segRs_get10 copyS_take16 g ▸ hb 10 (by decide))
      (segRs_get15 copyS_take16 g ▸ hb 15 (by decide)) hv _ (by simp [segAl])
  · show env.vars 130 + (BitVec.ofNat 64 24 + env.vars 131 * BitVec.ofNat 64 40) = _
    rw [b 16 _ _ (by decide) (copyS_get16 g), hw.s, add24, i40, hv, h130]
  · show env.vars 121 + (BitVec.ofNat 64 24 + env.vars 131 * BitVec.ofNat 64 40) = _
    rw [b 17 _ _ (by decide) (copyS_get17 g), hw.w, add24, i40, hv]
  · show env.vars 41 + env.vars 131 * BitVec.ofNat 64 8 = _
    rw [b 18 _ _ (by decide) (copyS_get18 g), hw.k, mul_lit, hv, hv,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]


end


section
variable {T : Type} {c : Call T} [Host]

/-- **`CopyWin` at a `copyS` cut**, from its aliases. -/
theorem copyW_at {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out H copyS P g st) (h130 : g 130 = c.hs.ptr) : CopyWin c g := by
  have base : ∀ r x n, (copyS.regions g)[r]? = some (x, n) →
      (copyS.envAt k g st.data).base r = x := fun _ _ _ h ↦ Env.base_eq h
  have al := fun x r o (h : copyS.aliases.lookup x = some (r, o)) ↦ hA.m.aliases x r o h
  have i40 : g 131 * BitVec.ofNat 64 40 = BitVec.ofNat 64 (40 * (g 131).toNat) := mul_lit _ _
  have a16 := al (.bin .add .W64 (.var 130) (copyOff (.var 131))) 16 24 (by decide)
  have a17 := al (.bin .add .W64 (.var 121) (copyOff (.var 131))) 17 24 (by decide)
  have a18 := al (.bin .add .W64 (.var 41) (.bin .mul .W64 (.var 131) (.lit 8))) 18 0 (by decide)
  rw [base 16 _ _ (copyS_get16 g)] at a16
  rw [base 17 _ _ (copyS_get17 g)] at a17
  rw [base 18 _ _ (copyS_get18 g), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at a18
  simp only [copyOff, Sym.eval, BinOp.apply, low_W64, ext_W64] at a16 a17 a18
  have v : ∀ j, (copyS.envAt k g st.data).vars j = g j := fun _ ↦ rfl
  rw [v, v] at a16 a17
  rw [v, v] at a18
  refine ⟨?_, ?_, a18.symm.trans (by rw [mul_lit])⟩
  · rw [sub24 a16, add24_sub, i40, h130]
  · rw [sub24 a17, add24_sub, i40]
end

/-! ## Bytes of the copy -/

/-- Two bytes of a range that does not wrap, at different offsets, are different. -/
theorem blk_ne {b : BitVec 64} {n x y : Nat} (hnw : NoWrap b n) (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) : b + BitVec.ofNat 64 x ≠ b + BitVec.ofNat 64 y := fun h ↦ by
  have := congrArg BitVec.toNat h
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- Bytes of apart ranges are different. -/
theorem ne_of_apart {a b : BitVec 64} {n m i j : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hi : i < n) (hj : j < m) : a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
  fun he ↦ Apart.not_inRange h ha hb hi (by rw [he]; exact inRange_of_lt _ hj)

/-- **A word of a stream's 40 bytes** keeps while they do. -/
theorem wordAt_keep40 {d d' : DataMem} {a : BitVec 64}
    (hs : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) {o v : Nat}
    (ho : o + 8 ≤ 40) (hw : WordAt d (a + BitVec.ofNat 64 o) 8 v) :
    WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_same hw fun i hi ↦ by rw [addr_add]; exact hs _ (by omega)

/-- **A stream's 40 bytes keep it.** -/
theorem StreamAt.keep {d d' : DataMem} {a : BitVec 64} {e : BitVec 64 × Nat}
    {s : ProverAsm.Model.Execute.Stream} (h : StreamAt d a e s)
    (hs : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    StreamAt d' a e s :=
  ⟨wordAt_keep40 hs (o := 16) (by decide) h.entries, wordAt_keep40 hs (o := 24) (by decide) h.len,
    h.present, h.size, wordAt_keep40 hs (o := 32) (by decide) h.next⟩

/-- **The copy's first `m` streams keep** while their bytes do. -/
theorem Copied.keep {T : Type} {c : Call T} {d d' : DataMem} {b : BitVec 64} {cc m : Nat}
    (h : Copied c d b cc m)
    (hs : ∀ i < 40 * m, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    Copied c d' b cc m := fun i hi hsz ↦
  have hb : ∀ j < 40, d'.get? (b + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) =
      d.get? (b + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [addr_add, hs _ (by omega), ← addr_add]
  ⟨StreamAt.keep (h i hi hsz).1 hb, fun o ho v hv ↦ wordAt_keep40 hb
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
    ((h i hi hsz).2 o ho v hv)⟩

/-! ## The windows are fresh -/

section
variable {T : Type} [Host] {c : Call T}

theorem Call.hs_mem : (c.hs.ptr, 40 * c.s.2.1.streams.size) ∈ c.reads := by
  simp [Call.reads, workerReads]

omit [Host] in
theorem ns_le_size (c : Call T) : c.ns ≤ c.s.2.1.streams.size := Nat.min_le_left _ _

omit [Host] in
theorem ns_le_nn (c : Call T) : c.ns ≤ c.nn := Nat.min_le_right _ _

/-- **A later cut's first sixteen regions are clean**, of positive size, none of their bytes outer
memory. -/
theorem seg_clean_lt (he : c.Entry) {B : Cut2} (hrs : B.rs.take 16 = segRs) {g : Nat → BitVec 64}
    (hb : BaseG c g) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {r : Nat} (hr : r < 16)
    {b : BitVec 64} {n : Nat} (h : (B.regions g)[r]? = some (b, n)) :
    c.fr.Clean b n ∧ 0 < n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  rcases Nat.lt_or_ge r 15 with h15 | h15
  · rw [seg_regions (segRs_take15 hrs) g h15] at h
    exact ⟨(seg_clean he hb hg hcc h).1, head0_pos h, (seg_clean he hb hg hcc h).2⟩
  · have : r = 15 := by omega
    subst this
    rw [segRs_get15 hrs g, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hg.pv]
    exact ⟨he.read_clean Call.pv_mem, by decide, fun i hi ↦ he.read_out Call.pv_mem hi⟩

/-- **The copy's windows at stream `i` are fresh**: the run's stream clean and read-only, the copy
in its block and the cursor in `start(a)`'s, both heapish and born. -/
theorem fresh_copy (he : c.Entry) {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (hcc : cc < c.hi) (hw : CopyWin c g) (hi : (g 131).toNat < c.ns)
    {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d)
    (hq1 : (g 121, 40 * c.ns) ∈ xb) (hq2 : (g 41, c.blk) ∈ xb)
    (hap : Apart (g 121) (40 * c.ns) (g 41) c.blk) (hk : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d c.Out copyS g 16 := by
  set i := (g 131).toNat with hi'
  have hsz := ns_le_size c
  have hnn := ns_le_nn c
  -- region 16: the run's stream
  obtain ⟨s1, s2, s3⟩ := arr_win he Call.hs_mem (o := 40 * i) (sz := 40) (by simp only; omega)
    (by decide)
  -- region 17: the copy; region 18: the cursor
  obtain ⟨w1, w2, w3⟩ := blk_sub hrt hq1 (o := 40 * i) (sz := 40) (by simp only; omega) (by decide)
  obtain ⟨k1, k2, k3⟩ := blk_sub hrt hq2 (o := 8 * i) (sz := 8) (by simp only [Call.blk]; omega)
    (by decide)
  have hnw1 := (hrt.handed _ (List.mem_append_left _ hq1)).2.1
  have hnw2 := (hrt.handed _ (List.mem_append_left _ hq2)).2.1
  have ap1718 : Apart (g 121 + BitVec.ofNat 64 (40 * i)) 40 (g 41 + BitVec.ofNat 64 (8 * i)) 8 :=
    apart_sub hap hnw1 hnw2 (by omega) (by simp only [Call.blk]; omega) (by decide) (by decide)
  have e16 := copyS_get16 g
  have e17 := copyS_get17 g
  have e18 := copyS_get18 g
  rw [hw.s] at e16
  rw [hw.w] at e17
  rw [hw.k] at e18
  have hlt : ∀ {r b n}, (copyS.regions g)[r]? = some (b, n) → r < 19 := fun h ↦ by
    have := regions_lt (B := copyS.toCut) h
    simpa [copyS, entryRs, envRs] using this
  have h0 : (copyS.regions g)[0]? = some (c.fr.base, frameSize + 8) := by
    rw [seg_regions (segRs_take15 copyS_take16) g (by decide), head0_regions, hb.g17]; rfl
  -- the copy's window is apart from every other region
  have ap17 : ∀ r2 b2 n2, r2 ≠ 17 → (copyS.regions g)[r2]? = some (b2, n2) →
      Apart (g 121 + BitVec.ofNat 64 (40 * i)) 40 b2 n2 := fun r2 b2 n2 hne h ↦ by
    have := hlt h
    rcases Nat.lt_or_ge r2 16 with h16 | h16
    · obtain ⟨hc, hn, -⟩ := seg_clean_lt he copyS_take16 hb hg hcc h16 h
      exact Fr.apart_of_heapish (by decide) hn (fun j hj ↦ w3 j hj) hc
    · rcases (show r2 = 16 ∨ r2 = 18 by omega) with rfl | rfl
      · rw [e16] at h; cases h
        exact Fr.apart_of_heapish (by decide) (by decide) (fun j hj ↦ w3 j hj) s1
      · rw [e18] at h; cases h
        exact ap1718
  -- the read-only windows are apart from the frame
  have ro' : ∀ r2, r2 < 19 → r2 ∉ copyS.ro → r2 = 0 ∨ r2 = 17 := fun r2 hr hn ↦ by
    simp only [copyS, roRs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    omega
  intro r hr b n hbn
  have hr19 := hlt hbn
  rcases (show r = 16 ∨ r = 17 ∨ r = 18 by omega) with rfl | rfl | rfl
  · rw [e16] at hbn; cases hbn
    refine ⟨fun j hj ↦ hk _ (s1.2.1 j hj), s1.1, fun r2 b2 n2 hne h2 hro ↦ ?_,
      fun _ ↦ s2, fun h ↦ absurd h (by decide)⟩
    rcases ro' r2 (hlt h2) (hro.resolve_left (by decide)) with rfl | rfl
    · rw [h0] at h2; cases h2; exact s3
    · rw [e17] at h2; cases h2
      exact Apart.symm' (ap17 16 _ _ (by decide) (by rw [e16]))
  · rw [e17] at hbn; cases hbn
    refine ⟨w1, w2, fun r2 b2 n2 hne h2 _ ↦ ap17 r2 b2 n2 hne h2, fun h ↦ absurd (by decide) h,
      fun _ j hj ↦ ?_⟩
    rcases w3 j hj with h | h
    · exact .inl (.inl (.inl h))
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rw [e18] at hbn; cases hbn
    refine ⟨k1, k2, fun r2 b2 n2 hne h2 hro ↦ ?_, fun h ↦ absurd (by decide) h, fun _ j hj ↦ ?_⟩
    · rcases ro' r2 (hlt h2) (hro.resolve_left (by decide)) with rfl | rfl
      · rw [h0] at h2; cases h2
        exact Fr.apart_of_heapish (by decide) (by decide) (fun j hj ↦ k3 j hj) he.ok.frame_clean
      · rw [e17] at h2; cases h2
        exact Apart.symm' ap1718
    · rcases k3 j hj with h | h
      · exact .inl (.inl (.inl h))
      · exact .inr (Option.isNone_iff_eq_none.mp h)

end

/-! ## The steps -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [Host] in
/-- `own1Idx` has none of the copy's ghosts. -/
theorem own1_copy : ∀ j ∈ own1Idx, j ≠ 131 ∧ j ≠ 144 ∧ j ≠ 145 ∧ j ≠ 146 ∧ j ≠ 134 := by
  unfold own1Idx; decide

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- **`InSeg` and `Curs` with streams to copy**: `start(a)`'s cursors are there. -/
theorem curs_pos {g : Nat → BitVec 64} {cc : Nat} {cb : List Region} {d : DataMem}
    (h : Curs c g cc cb d) (hns : 0 < c.ns) :
    g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ cb = [(g 42, c.blk), (g 41, c.blk)] ∧ Filled c d (g 41) (c.ka cc) c.nn := by
  rcases h with ⟨hn0, -, -, -⟩ | ⟨-, h41, h42, hcb, hf⟩
  · exact absurd (Nat.lt_of_lt_of_le hns (ns_le_nn c)) (by omega)
  · exact ⟨h41, h42, hcb, hf⟩

/-- **The copy's block and `start(a)`'s are apart**, both the segment's. -/
theorem copy_apart {σ' : RtState} {bl : Nat → List Region} {cc : Nat} {F : Nat → Cell}
    {d : MachineData} {sb cb : List Region} {q1 q2 : Region}
    (h : Mid c cc σ' bl (q1 :: sb ++ cb) F d) (hq2 : q2 ∈ cb) : Apart q1.1 q1.2 q2.1 q2.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2) (q1 :: (sb ++ cb)) := h.xbDisj.1.2
  exact (List.pairwise_cons.mp hp).1 q2 (List.mem_append_right _ hq2)

/-- **After the streams' `malloc`**: a stop on a null pointer, else the copy from stream `0`. -/
theorem mallocS_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 26) mallocS (PmS c) g st) : Goal k ρ c 26 g st := by
  obtain ⟨cc, cb, sb, t0, xb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hO, h130, hns, hblk⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨-, -, -, -, hokC, -⟩ := ok_streams
  obtain ⟨-, -, -, -, -, -, rM, -⟩ := ok_streams_regs
  set E := mallocS.envAt k g st.data with hE
  have h0 := region0 (B := mallocS) rfl hA
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wMallocS ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc0, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (stop_leaf he hρ hp (B := mallocS) rfl hA hm rM ok_abort.2.2.1 (by decide) hpc
      ((hblk.resolve_right fun h ↦ h.1 (nz_null (E := E) (x := .var 121) (v := g 121) rfl hc0.1)).2.2)).monoR fun _ h ↦ .inl (.inr h)
  have hm : Match E wMallocS.S1 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + copyS.i) := hpc
  have h121 : g 121 ≠ 0 := by
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at h1
    exact h1
  have hxb : xb = [(g 121, 40 * c.ns)] := by
    rcases hblk with ⟨h, -, -⟩ | ⟨-, h⟩
    · exact absurd h h121
    · exact h
  subst hxb
  obtain ⟨h41, -, hcb, -⟩ := curs_pos hO.curs hns
  simp only [edgeL, Bool.and_eq_true] at hokC
  set σ : List (Nat × Sym) := (131, .lit 0) :: cpWin (.lit 0) with hσ
  have hK : KeepsG σ = true := rfl
  have hkeep := gOf_keep hK E
  set g' := gOf σ E with hg'
  have k' : ∀ j, j ≠ 131 → j ≠ 144 → j ≠ 145 → j ≠ 146 → g' j = g j := fun j a b c d ↦
    gOf_none (by simp only [σ, cpWin, List.lookup, beq_eq_false_iff_ne.mpr a,
      beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d]) E
  have hw : CopyWin c g' := copyW_of (fun _ _ ↦ rfl) h130 (k' 121 (by decide) (by decide)
    (by decide) (by decide)) (k' 41 (by decide) (by decide) (by decide) (by decide))
  have g131 : g' 131 = 0#64 := rfl
  have hg2 : Ghosts c g' cc := hg.keep hkeep
  have hbg2 : BaseG c g' := hbg.keep hkeep
  have hk1 : ∀ j ∈ own1Idx, g' j = g j := fun j hj ↦ by
    obtain ⟨a, b, c, d, -⟩ := own1_copy j hj
    exact k' j a b c d
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within hokC.1)
  have hmid' := hmid.leaf he hlo hhi (hm.kept_ro hA.wf) h0 hs
  have hsb : ∀ q ∈ sb ++ cb, q ∈ (g 121, 40 * c.ns) :: sb ++ cb := fun q hq ↦ by
    rw [List.cons_append]; exact List.mem_cons_of_mem _ hq
  have h41' : g' 41 = g 41 := k' 41 (by decide) (by decide) (by decide) (by decide)
  have h121' : g' 121 = g 121 := k' 121 (by decide) (by decide) (by decide) (by decide)
  have h130' : g' 130 = c.hs.ptr := (k' 130 (by decide) (by decide) (by decide) (by decide)).trans h130
  have hB : At2 k c.m0 frameSize c.Out (heap c 27) copyS (fun g2 d2 ↦ (∀ i < 32,
      d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
        st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PcS c g2 d2) g' st' := by
    refine hA.next hm hpc hokC.1 ?_ ?_ ?_ ?_ fun hhdr ↦ ?_
    · show Fresh2 c.m0 st'.data c.Out copyS g' 16
      rw [hcb] at hmid'
      refine fresh_copy he hbg2 hg2 hhi hw (by rw [g131]; exact hns) hmid'.rt
        (by rw [h121']; simp) (by rw [h41']; simp) ?_ hmid'.kept
      rw [h121', h41']
      exact copy_apart hmid' (q2 := (g 41, c.blk)) (by simp)
    · show ∀ q ∈ copyS.aliases, q.1.eval (copyS.envAt k g' st'.data) =
        (copyS.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2
      exact aliases_copy hg2 hw h130' (fun _ _ ↦ rfl) fun _ ↦ rfl
    · exact seg_bounds (c := c) ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
        (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
        (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
        fun _ ↦ rfl
    · exact covered_cov (fun _ _ ↦ rfl) hokC.2 fun _ h ↦ h
    · show PcS c g' st'.data
      refine ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [h121']; exact hmid'⟩,
        hO.leaf he hk1 hmid hsb h0 hs hhdr, h130', by rw [h121']; exact h121,
        by rw [g131]; exact hns, ?_⟩
      rw [g131]
      intro i hi
      exact absurd hi (by simp)
  exact .done _ (.inr ⟨27, _, At2.hdr hA hB rfl rfl (hdr_post (B := mallocS) rfl)
    (hdr_post (B := copyS) rfl) fun j hj ↦ hk1 j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      unfold own1Idx; rcases hj with rfl | rfl | rfl | rfl <;> decide),
    μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hkeep 26 (by decide))⟩)

end

/-! ## The copy's loop -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **Stream `i`'s copy**: what the copy's leaf wrote at the window of region 17, stream `i` with
`next` the cursor, its name's words as at the entry (`Copied`'s stream `i`). -/
theorem copy_stream (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (hmid : Mid c cc σ' bl xb F d)
    (hhi : cc < c.hi) {g : Nat → BitVec 64} (hw : CopyWin c g) {i : Nat} (hi : i < c.ns)
    (h131 : (g 131).toNat = i) (hfil : Filled c d.dmem (g 41) (c.ka cc) c.nn) {st' : MachineState}
    {S : SState} (hm : Match (copyS.envAt k g d) S st'.data)
    (hwr : (∀ o ∈ [0, 8, 16, 24], ∀ j < 8, findWrite 17 (o + j) S.mem = some (.load 16 o 8, j)) ∧
      ∀ j < 8, findWrite 17 (32 + j) S.mem = some (.load 18 0 8, j)) :
    ∀ hs : i < c.s.2.1.streams.size,
      StreamAt st'.data.dmem (g 121 + BitVec.ofNat 64 (40 * i)) (c.es i)
        { c.s.2.1.streams[i] with next := (curAt c (c.ka cc) i).toNat } ∧
      ∀ o ∈ [0, 8], ∀ v : Nat,
        WordAt c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v →
        WordAt st'.data.dmem (g 121 + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v := by
  intro hs
  set E := copyS.envAt k g d with hE
  obtain ⟨hst, -⟩ := he.stream i hs
  have b16 : E.base 16 = c.hs.ptr + BitVec.ofNat 64 (40 * i) := by
    rw [Env.base_eq (copyS_get16 g), hw.s, h131]
  have b18 : E.base 18 = g 41 + BitVec.ofNat 64 (8 * i) := by
    rw [Env.base_eq (copyS_get18 g), hw.k, h131]
  have r17 : E.regions[17]? = some (g 121 + BitVec.ofNat 64 (40 * i), 40) := by
    show (copyS.regions g)[17]? = _
    rw [copyS_get17, hw.w, h131]
  have hsz : 40 * c.s.2.1.streams.size ≤ (c.hs.ptr, 40 * c.s.2.1.streams.size).2 := le_rfl
  -- a word of the run's stream, as at the entry
  have src : ∀ o, o + 8 ≤ 40 → ∀ {v : Nat}, WordAt c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i) +
      BitVec.ofNat 64 o) 8 v → E.load 16 o 8 = BitVec.ofNat 64 v := fun o ho v hv ↦ by
    refine load_of b16 ?_
    rw [addr_add] at hv ⊢
    exact hmid.word he hhi Call.hs_mem (by simp only; omega) hv
  have wr : ∀ o ∈ [0, 8, 16, 24], ∀ {v : Nat},
      WordAt c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (g 121 + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v :=
    fun o ho v hv ↦ by
      have h := word_of_write hm r17 (o := o) (by simp at ho; omega) (hwr.1 o ho)
      rwa [show (Sym.load 16 o 8).eval E = E.load 16 o 8 from rfl, src o (by simp at ho; omega) hv,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt_lt8 hv)] at h
  have hnext : WordAt st'.data.dmem (g 121 + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 32) 8
      (curAt c (c.ka cc) i).toNat := by
    have h := word_of_write hm r17 (o := 32) (by decide) hwr.2
    have hl : E.load 18 0 8 = curAt c (c.ka cc) i := by
      have hf : WordAt E.mem0 (g 41 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0) 8
          (curAt c (c.ka cc) i).toNat := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hfil i (Nat.lt_of_lt_of_le hi (ns_le_nn c))
      rw [load_of b18 hf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rwa [show (Sym.load 18 0 8).eval E = E.load 18 0 8 from rfl, hl] at h
  refine ⟨⟨wr 16 (by simp) hst.entries, wr 24 (by simp) hst.len, hst.present, hst.size, hnext⟩,
    fun o ho v hv ↦ wr o ?_ hv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
  omega

end

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] [Host] in
theorem inc_ofNat (x : BitVec 64) : x + BitVec.ofNat 64 1 = BitVec.ofNat 64 (x.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- **The copy's windows are the run's**: stream `i` read, its copy's 40 bytes and the cursor in the segment's blocks. -/
theorem copyS_win (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {d : MachineData} {cc : Nat} (hcc : cc < c.hi) {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} (hmid : Mid c cc σ' bl xb F d) (hw : CopyWin c g) (hi : (g 131).toNat < c.ns)
    (h1 : (g 121, 40 * c.ns) ∈ xb) (h2 : (g 41, c.blk) ∈ xb) :
    ∀ r, 16 ≤ r → ∀ b n, (copyS.regions g)[r]? = some (b, n) → ∀ t < n, ρ.Rd d.dmem (b + BitVec.ofNat 64 t) ∧ (r ∉ copyS.ro → ρ.Wr d.dmem (b + BitVec.ofNat 64 t)) :=
  fun r hr b n hbn t ht ↦ by
    have hr19 : r < 19 := by
      have := regions_lt (B := copyS.toCut) hbn
      simpa [copyS, entryRs, envRs] using this
    have hsz := ns_le_size c
    have hnn := ns_le_nn c
    rcases (show r = 16 ∨ r = 17 ∨ r = 18 by omega) with rfl | rfl | rfl
    · rw [copyS_get16 g, hw.s] at hbn
      cases hbn
      exact ⟨hρ.rd Call.hs_mem (o := 40 * (g 131).toNat) (by simp only; omega) _ t ht, fun h ↦ absurd (by decide) h⟩
    · rw [copyS_get17 g, hw.w] at hbn
      cases hbn
      have := hρ.block he hcc.le hmid h1 (q := g 121 + BitVec.ofNat 64 (40 * (g 131).toNat) + BitVec.ofNat 64 t)
        (by rw [addr_add]; exact inRange_of_lt _ (by simp only; omega))
      exact ⟨this.1, fun _ ↦ this.2⟩
    · rw [copyS_get18 g, hw.k] at hbn
      cases hbn
      have := hρ.block he hcc.le hmid h2 (q := g 41 + BitVec.ofNat 64 (8 * (g 131).toNat) + BitVec.ofNat 64 t)
        (by rw [addr_add]; exact inRange_of_lt _ (by simp only [Call.blk]; omega))
      exact ⟨this.1, fun _ ↦ this.2⟩

/-- **The copy's loop**: stream `i` copied, then the next stream (`copyS`) or the copy's end
(`cntS`, the streams copied). -/
theorem copyS_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 27) copyS (PcS c) g st) : Goal k ρ c 27 g st := by
  obtain ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hO, h130, h121, hi, hcop⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨-, -, -, -, -, -, hcvL, -, hcvX, -⟩ := ok_streams
  obtain ⟨hokL, hokX, wL1, wL2, wX1, wX2⟩ := ok_copyS
  have hw := copyW_at hA h130
  set i := (g 131).toNat with hi'
  have hns : 0 < c.ns := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hns64 : c.ns < 2 ^ 64 := Nat.lt_of_le_of_lt (ns_le_size c) (wordAt_lt8 he.streams.2.2.1)
  obtain ⟨h41, -, hcb, hfil⟩ := curs_pos hO.curs hns
  set E := copyS.envAt k g st.data with hE
  have h0 := region0 (B := copyS) rfl hA
  have hq1 : (g 121, 40 * c.ns) ∈ (g 121, 40 * c.ns) :: sb ++ cb := by simp
  have hle : 40 * i + 40 ≤ 40 * c.ns := by omega
  have r17 : E.regions[17]? = some (g 121 + BitVec.ofNat 64 (40 * i), 40) := by
    show (copyS.regions g)[17]? = _
    rw [copyS_get17, hw.w]
  have hnw1 := (hmid.rt.handed _ (List.mem_append_left _ hq1)).2.1
  obtain ⟨-, -, w3⟩ := blk_sub hmid.rt hq1 (o := 40 * i) (sz := 40) (by simp only; omega) (by decide)
  -- a leaf: its memory, its facts
  have leaf : ∀ {S : SState} {st' : MachineState} {σ : List (Nat × Sym)} {B : Cut2},
      Match E S st'.data → edgeOk2 σ copyS B 16 S (limW 40) = true →
      (∀ o ∈ [0, 8, 16, 24], ∀ j < 8, findWrite 17 (o + j) S.mem = some (.load 16 o 8, j)) →
      (∀ j < 8, findWrite 17 (32 + j) S.mem = some (.load 18 0 8, j)) →
      Mid c cc σ' bl ((g 121, 40 * c.ns) :: sb ++ cb) (c.x0 cc).1.1.cells st'.data ∧
      (∀ q ∈ sb ++ cb, ∀ j < q.2, st'.data.dmem.get? (q.1 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (q.1 + BitVec.ofNat 64 j)) ∧
      (∀ j < 16, st'.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 j) =
        st.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 j)) ∧
      Copied c st'.data.dmem (g 121) cc (i + 1) := by
    intro S st' σ B hm hok w1 w2
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hok)
    have off : ∀ {p : BitVec 64}, ¬InRange c.fr.base (workerFrame + 8) p →
        (∀ t < 40, p ≠ g 121 + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 t) →
        st'.data.dmem.get? p = st.data.dmem.get? p := fun hp hw' ↦
      leaf_off_win he h0 r17 hs hp hw'
    refine ⟨hmid.leaf_blk he hlo hhi (hm.kept_ro hA.wf) h0 hq1 (o := 40 * i) (sz := 40) hle r17 hs,
      fun q hq j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · have hq' : q ∈ (g 121, 40 * c.ns) :: sb ++ cb := by
        rw [List.cons_append]; exact List.mem_cons_of_mem _ hq
      have hap := copy_apart hmid (q2 := q) (sb := []) (cb := sb ++ cb) (by simpa using hq)
      have hnwq := (hmid.rt.handed _ (List.mem_append_left _ hq')).2.1
      refine off (hmid.blk_off he hq' hj) fun t ht ↦ ?_
      rw [addr_add]
      exact (ne_of_apart hap hnw1 hnwq (by omega) hj).symm
    · refine off (read_off he Call.group_mem hj) fun t ht he' ↦ ?_
      exact Fr.heapish_not_clean (w3 t ht) (he.read_clean Call.group_mem) hj he'.symm
    · intro j hj hsz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hb : ∀ t < 40, st'.data.dmem.get? (g 121 + BitVec.ofNat 64 (40 * j) +
            BitVec.ofNat 64 t) = st.data.dmem.get? (g 121 + BitVec.ofNat 64 (40 * j) +
              BitVec.ofNat 64 t) := fun t ht ↦ by
          refine off ?_ fun t' ht' ↦ ?_
          · rw [addr_add]; exact hmid.blk_off he hq1 (by simp only; omega)
          · simp only [addr_add]
            exact blk_ne hnw1 (by omega) (by omega) (by omega)
        exact ⟨StreamAt.keep (hcop j hj hsz).1 hb, fun o ho v hv ↦ wordAt_keep40 hb
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
          ((hcop j hj hsz).2 o ho v hv)⟩
      · exact copy_stream he hmid hhi hw hi rfl hfil hm ⟨w1, w2⟩ hsz
  have h26 : ∀ σ : List (Nat × Sym), KeepsG σ = true → gOf σ E 26 = g 26 := fun σ h ↦
    gOf_keep h E 26 (by decide)
  have hcov : ∀ {σ : List (Nat × Sym)} {B : Cut2} {j : Nat} {d : MachineData},
      copyS.dirty.all (covered σ [] copyS B) = true →
      ∀ a, InLim E (copyS.dirty ++ limW 40) a ∨ heap c 27 g a →
        InLim (B.envAt k (gOf σ E) d) B.dirty a ∨ heap c j (gOf σ E) a := by
    intro σ B j d hcv a h
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact Or.inl (covered_all (fun _ _ ↦ rfl) hcv h)
      · rcases inLim_win h with h | ⟨b, n, hb, t, ht, rfl⟩
        · exact Or.inl (covered_all (fun _ _ ↦ rfl) hcv h)
        · rw [r17] at hb; cases hb
          exact Or.inr (Or.inl (w3 t ht))
    · exact Or.inr h
  have hdrK : ∀ (σ : List (Nat × Sym)), (∀ j ∈ [61, 62, 102, 103], σ.lookup j = none) →
      ∀ j ∈ [61, 62, 102, 103], gOf σ E j = g j := fun σ h j hj ↦ gOf_none (h j hj) E
  refine At2.walkE hρ.ok hp hA (hρ.cutM he hA rfl rfl (by decide) hg hhi (copyS_win he hρ hhi hmid hw hi hq1 (by rw [hcb]; simp))) wCopyS ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next stream
    have hm : Match E wCopyS.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + copyS.i) := hpc
    obtain ⟨hmid', hblk', hgrp', hcop'⟩ := leaf hm hokL wL1 wL2
    have hlt : i + 1 < c.ns := by
      have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
      have hne : c.ns ≠ i + 1 := fun h ↦ hc1 (by
        show g 128 = g 131 + BitVec.ofNat 64 1
        rw [inc_ofNat, hO.ns, h])
      omega
    set σ : List (Nat × Sym) := (131, inc 131) :: cpWin (inc 131) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, j ≠ 131 → j ≠ 144 → j ≠ 145 → j ≠ 146 → g' j = g j := fun j a b c d ↦
      gOf_none (by simp only [σ, cpWin, List.lookup, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d]) E
    have h121' : g' 121 = g 121 := k' 121 (by decide) (by decide) (by decide) (by decide)
    have h41' : g' 41 = g 41 := k' 41 (by decide) (by decide) (by decide) (by decide)
    have h130' : g' 130 = c.hs.ptr :=
      (k' 130 (by decide) (by decide) (by decide) (by decide)).trans h130
    have g131 : (g' 131).toNat = i + 1 := by
      show (g 131 + BitVec.ofNat 64 1).toNat = _
      rw [inc_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw' : CopyWin c g' := copyW_of (fun _ _ ↦ rfl) h130 h121' h41'
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hk1 : ∀ j ∈ own1Idx, g' j = g j := fun j hj ↦ by
      obtain ⟨a, b, c, d, -⟩ := own1_copy j hj
      exact k' j a b c d
    have hB : At2 k c.m0 frameSize c.Out (heap c 27) copyS (fun g2 d2 ↦ (∀ i < 32,
        d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PcS c g2 d2) g' st' := by
      refine hA.next hm hpc hokL ?_ ?_ ?_ (hcov hcvL) fun hhdr ↦ ?_
      · show Fresh2 c.m0 st'.data c.Out copyS g' 16
        rw [hcb] at hmid'
        refine fresh_copy he hbg2 hg2 hhi hw' (by rw [g131]; exact hlt)
          hmid'.rt (by rw [h121']; simp) (by rw [h41']; simp) ?_ hmid'.kept
        rw [h121', h41']
        exact copy_apart hmid' (q2 := (g 41, c.blk)) (by simp)
      · show ∀ q ∈ copyS.aliases, q.1.eval (copyS.envAt k g' st'.data) =
          (copyS.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2
        exact aliases_copy hg2 hw' h130' (fun _ _ ↦ rfl) fun _ ↦ rfl
      · exact seg_bounds (c := c) ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
          (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
          (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
          fun _ ↦ rfl
      · show PcS c g' st'.data
        refine ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [h121']; exact hmid'⟩,
          hO.keep hk1 hhdr hblk' hgrp', h130', by rw [h121']; exact h121, by rw [g131]; exact hlt,
          ?_⟩
        rw [h121', g131]
        exact hcop'
    refine .done _ (.inr ⟨27, _, At2.hdr hA hB rfl rfl (hdr_post (B := copyS) rfl)
      (hdr_post (B := copyS) rfl) (hdrK σ (by decide)), μ_inner (by decide) (by decide)
      (by decide) (by decide) rfl (h26 σ hK) ?_⟩)
    show 2 ^ 64 - (g' 131).toNat < 2 ^ 64 - (g 131).toNat
    rw [g131]
    have : c.ns < 2 ^ 64 := Nat.lt_of_le_of_lt (ns_le_size c) (wordAt_lt8 he.streams.2.2.1)
    omega
  · -- the copy's end
    have hm : Match E wCopyS.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + cntS.i) := hpc
    obtain ⟨hmid', hblk', hgrp', hcop'⟩ := leaf hm hokX wX1 wX2
    have heq : i + 1 = c.ns := by
      have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        Bool.not_eq_false', beq_iff_eq] at hc1
      have h1 : g 128 = g 131 + BitVec.ofNat 64 1 := hc1
      rw [inc_ofNat, hO.ns] at h1
      have := congrArg BitVec.toNat h1
      have hns64 : c.ns < 2 ^ 64 := Nat.lt_of_le_of_lt (ns_le_size c) (wordAt_lt8 he.streams.2.2.1)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hns64,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    set σ : List (Nat × Sym) := [(134, .var 121)] with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, j ≠ 134 → g' j = g j := fun j a ↦
      gOf_none (by simp only [σ, List.lookup, beq_eq_false_iff_ne.mpr a]) E
    have g134 : g' 134 = g 121 := rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hk1 : ∀ j ∈ own1Idx, g' j = g j := fun j hj ↦ k' j (own1_copy j hj).2.2.2.2
    have hpg' : PredG c g' := ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
      (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
      (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 28) cntS (fun g2 d2 ↦ (∀ i < 32,
        d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PcN c g2 d2) g' st' := by
      refine hA.next hm hpc hokX (fresh2_none (by decide))
        (seg_aliases hg2 (segRs_get10 (B := cntS) rfl _) (segRs_get15 (B := cntS) rfl _)
          fun _ ↦ rfl)
        (seg_bounds hpg' fun _ ↦ rfl) (hcov hcvX) fun hhdr ↦ ?_
      show PcN c g' st'.data
      refine ⟨cc, cb, sb, t0, [(g' 134, 40 * c.ns)],
        ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g134]; exact hmid'⟩,
        hO.keep hk1 hhdr hblk' hgrp', .inr ⟨hns, by rw [g134]; exact h121, rfl, ?_⟩⟩
      rw [g134, ← heq]
      exact hcop'
    exact .done _ (.inr ⟨28, _, At2.hdr hA hB rfl rfl (hdr_post (B := copyS) rfl)
      (hdr_post (B := cntS) rfl) (hdrK σ (by decide)),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (h26 σ hK)⟩)

end

#guard_axioms mallocS_step
#guard_axioms copyS_step

end

end ProverX64V3Clmul.Execute.SegRun.Worker
