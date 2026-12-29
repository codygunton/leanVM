module

public import ProverX64V3Clmul.Execute.SegRun.Top.BridgeDef
public import ProverX64V3Clmul.Execute.SegRun.Top.BridgePart

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Bridge`:
`at2_of_base`, `word_byte`, `sc_saved`, `stepsWord_off`, `of_gOf`, `notInRange_of_apart`, `base_mapped`, `NoH`, `sc_at`, `ret_word`, `region_base`, `wIdx_of_wrs`, `ret_mapped`, `lv_not_runRo`, `wordAt_frame`, `not_out_of_wIdx`, `sc_known`, `ret_byte`, `wIdx_lt`, `base_of_at2`, `regions`, `wrs_of_wIdx`, `g17`, `not_baseRo_of_wIdx`, `out_of_not_wIdx`, `inRange_of_lt`, `baseRegions_length`, `spill_ok`, `wIdx_of`, `frame_byte`, `BaseG`, `inRange_exists`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Hints (byteOf_eq' wordAt_of_kword)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- No heap part. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- A byte of a range is its base plus an offset below its length (as
`ProverAsm.Commit.X64.InRange.exists`, whose module this one does not import). -/
private theorem inRange_exists {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

/-- **The `Run`'s steps word is off the constant reads** (`Layout.runOff`). -/
theorem Layout.stepsWord_off [Kraken.Labels] {c : Ctx} (hL : Layout c) {p : BitVec 64}
    (hp : InRange (c.ra + 264#64) 8 p) : RunOff c p := by
  obtain ⟨k, hk, rfl⟩ := inRange_exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hL.runOff _ (inRange_off0 (show 264 + k < 288 by omega))

/-- **The templates' shared ghosts**: the entry's (`Fixed`), the label regions' bases, the plan's
words `8`, `16`, `40`, `32` (40 to 43), `IN_TASK`'s address (44). -/
structure BaseG [Host] (c : Ctx) (it : BitVec 64) (g : Nat → BitVec 64) : Prop where
  fixed : Fixed c.m0 Serial.frameSize g
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = gotAddr "calloc"
  g21 : g 21 = gotAddr "bcmp"
  g22 : g 22 = addrOf Serial.lcpi0
  g23 : g 23 = addrOf Serial.lcpi1
  g24 : g 24 = addrOf ProverAsm.Runtime.topologyLabel
  plan8 : (g 40).toNat = wordOf c.m0.dmem (c.pl + 8#64) 8
  plan16 : (g 41).toNat = wordOf c.m0.dmem (c.pl + 16#64) 8
  plan40 : (g 42).toNat = wordOf c.m0.dmem (c.pl + 40#64) 8
  plan32 : (g 43).toNat = wordOf c.m0.dmem (c.pl + 32#64) 8
  it : g 44 = it

end

public section

variable [Kraken.Labels] {c : Ctx}

theorem baseRegions_length (c : Ctx) : (baseRegions c).length = 13 := rfl

omit [Kraken.Labels] in
theorem wIdx_of : ∀ r < 13, r ∉ Serial.baseRo → r ∈ wIdx := by decide

omit [Kraken.Labels] in
theorem not_baseRo_of_wIdx : ∀ r ∈ wIdx, r ∉ Serial.baseRo := by decide

omit [Kraken.Labels] in
theorem wIdx_lt : ∀ r ∈ wIdx, r < 13 := by decide

/-- A writable base region is one of `wrs`. -/
theorem wrs_of_wIdx {r : Nat} (hr : r ∈ wIdx) {b : Region} (hb : (baseRegions c)[r]? = some b) :
    b ∈ wrs c := by
  simp only [wIdx, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp [wrs]

/-- Each of `wrs` is a writable base region. -/
theorem wIdx_of_wrs {b : Region} (hb : b ∈ wrs c) : ∃ r ∈ wIdx, (baseRegions c)[r]? = some b := by
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩,
    ⟨5, by decide, rfl⟩]

/-- **A live block of the call holds no constant pool's byte** (`.LCPI485_*`). -/
theorem Sofar.lv_not_runRo (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) {q : Label × List UInt8}
    (hq : q ∈ runRoData) {i : Nat} (hi : i < 16) :
    ¬ InRange b.1 b.2 (addrOf q.1 + BitVec.ofNat 64 i) :=
  let ⟨h1, h2, h3⟩ := hL.runRo0 q hq i hi
  h.lv_not_entry hb h1 h2 h3

omit [Kraken.Labels] in
/-- A byte of two apart ranges is in at most one. -/
theorem notInRange_of_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange a n q) : ¬ InRange b k q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hq; rw [inRange_iff hb] at hq'
  unfold Apart at h
  omega

omit [Kraken.Labels] in
/-- Byte `i` of `n` bytes from `b` is in them. -/
theorem inRange_of_lt {b : BitVec 64} {n i : Nat} (hn : n < 2 ^ 64) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of a base region that is not writable is outer memory. -/
theorem out_of_not_wIdx (hL : Layout c) {r : Nat} (hr : r ∉ wIdx) {b : Region}
    (hb : (baseRegions c)[r]? = some b) {i : Nat} (hi : i < b.2) : Out c (b.1 + BitVec.ofNat 64 i) := by
  rintro ⟨w, hw, hin⟩
  obtain ⟨j, hj, hbj⟩ := wIdx_of_wrs hw
  have hne : j ≠ r := fun h ↦ hr (h ▸ hj)
  have hap := hL.apart j r w b hj hne hbj hb
  have hnw := hL.noWrap b (List.mem_of_getElem? hb)
  have hnw' := hL.noWrap w (List.mem_of_getElem? hbj)
  have hb2 : b.2 < 2 ^ 64 := by
    have := (List.mem_of_getElem? hb)
    simp only [baseRegions, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  exact notInRange_of_apart hap.symm hnw hnw' (inRange_of_lt hb2 hi) hin

/-- A byte of a writable region is not outer memory. -/
theorem not_out_of_wIdx {r : Nat} (hr : r ∈ wIdx) {b : Region}
    (hb : (baseRegions c)[r]? = some b) {i : Nat} (hi : i < b.2) :
    ¬ Out c (b.1 + BitVec.ofNat 64 i) := fun h ↦ by
  have hw := wrs_of_wIdx hr hb
  have hb2 : b.2 < 2 ^ 64 := by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h <;> subst h <;> simp
  exact h ⟨b, hw, inRange_of_lt hb2 hi⟩

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

theorem BaseG.g17 (hg : BaseG c it g) : g 17 = c.R - 8#64 := by
  rw [hg.fixed.base_eq]
  show rspOf c.m0 - BitVec.ofNat 64 2448 = rspOf c.m0 - 2440#64 - 8#64
  rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
  abel

/-- **A template's regions**: the base regions, then its own. -/
theorem BaseG.regions (hg : BaseG c it g) (i : Nat) (regs : List (Reg64 × Sym))
    (words : List Write) (rs : List (Nat × Nat)) (al : List (Sym × Nat × Int))
    (ro born : List Nat) (vregs : List (RegMm × List Sym)) (ret : Nat)
    (labs : List (Label × Nat)) (bnds : List (Sym × Nat)) (dty : List (Nat × Nat × Nat)) :
    (Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g =
      baseRegions c ++ rs.map fun p ↦ (g p.1, p.2) := by
  show (Serial.baseRs ++ rs).map (fun p ↦ (g p.1, p.2)) = _
  rw [List.map_append]
  congr 1
  have hr : ∀ r : Reg64, g r.idx = reg c.m0 r := hg.fixed.regs
  simp only [Serial.baseRs, List.map_cons, List.map_nil, hg.g17, hr, hg.g18, hg.g19, hg.g20,
    hg.g21, hg.g22, hg.g23, hg.g24]
  rfl

/-- A base region's place in a template. -/
theorem BaseG.region_base (hg : BaseG c it g) {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)}
    {ro born : List Nat} {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)} {r : Nat} (hr : r < 13) :
    ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g)[r]? = (baseRegions c)[r]? := by
  rw [hg.regions, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]

/-- **The ghosts across an edge** that binds none of them (`σ` from 45 on). -/
theorem BaseG.of_gOf (hg : BaseG c it g) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {env : Env} (hv : ∀ j, env.vars j = g j) : BaseG c it (gOf σ env) := by
  have hs : ∀ j < 45, gOf σ env j = g j := fun j hj ↦ by
    unfold gOf sv
    have : σ.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := hσ q hq
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [this]
    exact hv j
  refine ⟨⟨fun r ↦ (hs _ (by cases r <;> decide)).trans (hg.fixed.regs r),
      (hs 16 (by decide)).trans hg.fixed.ret, by rw [hs 17 (by decide)]; exact hg.fixed.base⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hs _ (by decide)]
  exacts [hg.g18, hg.g19, hg.g20, hg.g21, hg.g22, hg.g23, hg.g24, hg.plan8, hg.plan16,
    hg.plan40, hg.plan32, hg.it]

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

omit [Host] in
/-- A word of the frame (`R + o`), as bytes of region 0 at `o + 8`. -/
theorem frame_byte [Kraken.Labels] {c : Ctx} {d : DataMem} {o off v : Nat}
    (h : WordAt d (c.R + BitVec.ofNat 64 o) 8 v) (ho : o + 8 = off) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf x i) := by
  subst ho
  rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; abel, get?_of_wordAt h hi, byteOf_eq', hx]

omit [Host] in
/-- A word's bytes at `a + 0 + i`. -/
theorem word_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf x i) := by
  rw [Nat.zero_add, get?_of_wordAt h hi, byteOf_eq', hx]

/-- **The frame's 16-byte spills are aligned** (`Serial.spillAligned`). -/
theorem spill_ok (hg : BaseG c it g) (hL : Layout c) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2456))
    (h10 : env.regions[10]? = some (addrOf Serial.lcpi0, 16))
    (h11 : env.regions[11]? = some (addrOf Serial.lcpi1, 16)) :
    ∀ q ∈ Serial.spillAligned, (q.1.eval env).toNat < q.2 := by
  have hb : (c.R - 8#64).toNat % 16 = 8 := by
    rw [← hg.g17, hg.fixed.base_eq]; exact toNat_sub2448_mod16 hL.align
  have hq : ∀ o : Nat, o < 2 ^ 64 → (o + 8) % 16 = 0 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
    intro o ho h16
    show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h0 o]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_add_mod16 hb ho, Nat.add_comm, h16]
    decide
  have hl : ∀ (r : Nat) (b : BitVec 64), env.regions[r]? = some (b, 16) → b.toNat % 16 = 0 →
      ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
    intro r b hr hb16
    show (BinOp.apply .and .W64 ((Sym.ptr r ((0 : Nat) : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr hr 0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hb16]
    decide
  intro q hq'
  simp only [Serial.spillAligned, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq 136 (by decide) (by decide)
  · exact hq 488 (by decide) (by decide)
  · exact hq 904 (by decide) (by decide)
  · exact hq 920 (by decide) (by decide)
  · exact hq 1752 (by decide) (by decide)
  · exact hl 10 _ h10 hL.lcpi.1
  · exact hl 11 _ h11 hL.lcpi.2

/-- The entry's return address is data memory: the frame's last 8 bytes. -/
theorem Layout.ret_mapped (hL : Layout c) : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj ↦ by
  have := hL.mapped _ (List.mem_cons_self) (2448 + j) (by omega)
  rwa [show c.R - 8#64 + BitVec.ofNat 64 (2448 + j) = rspOf c.m0 + BitVec.ofNat 64 j by
    unfold Ctx.R; rw [BitVec.ofNat_add, show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
    abel] at this

/-- The entry's return address, as a word. -/
theorem Layout.ret_word (hL : Layout c) :
    WordAt c.m0.dmem (rspOf c.m0) 8 (word c.m0.dmem (rspOf c.m0)).toNat :=
  wordAt_of_kword fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range]
    exact get?_of_word hL.ret_mapped hj'

/-- The return address's bytes, from `Saved`. -/
theorem ret_byte {d : DataMem} (hL : Layout c) (h : WordAt d (c.R + 2440#64) 8
    (wordOf c.m0.dmem (rspOf c.m0) 8)) {i : Nat} (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (2448 + i)) = some (Sym.byteOf (word c.m0.dmem (rspOf c.m0)) i) := by
  rw [hL.ret_word.2] at h
  exact frame_byte h rfl rfl hi

/-- The regions that every template has are data memory at a cut. -/
theorem Sofar.base_mapped (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) : ∀ b ∈ baseRegions c, Mapped d b.1 b.2 := by
  intro b hb i hi
  have w : ∀ r ∈ wrs c, i < r.2 → (d.get? (r.1 + BitVec.ofNat 64 i)).isSome := fun r hr hi ↦
    h.wrs_mapped ⟨r, hr, inRange_off0 hi⟩
  have g : ∀ l ∈ runtimeSyms, i < 8 → (d.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := fun l hl hi ↦
    (h.got.1 l hl).1.1 i hi
  have e : ∀ p, InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p → (d.get? p).isSome :=
    fun p hp ↦ have ⟨h1, h2, h3⟩ := hL.entry0 p hp; h.kept p (fun hs ↦ hs.elim h1 h2) h3
  have ro : ∀ q ∈ runRoData, i < 16 → (d.get? (addrOf q.1 + BitVec.ofNat 64 i)).isSome := fun q hq hi ↦
    have ⟨h1, h2, h3⟩ := hL.runRo0 q hq i hi; h.kept _ (fun hs ↦ hs.elim h1 h2) h3
  simp only [baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact e _ ⟨_, List.mem_cons_self, inRange_off0 hi⟩
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · have ⟨bs, hq⟩ : ∃ bs, (Serial.lcpi0, bs) ∈ runRoData := ⟨_, List.mem_cons_self⟩
    exact ro (Serial.lcpi0, bs) hq hi
  · have ⟨bs, hq⟩ : ∃ bs, (Serial.lcpi1, bs) ∈ runRoData := ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    exact ro (Serial.lcpi1, bs) hq hi
  · exact e _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_off0 hi⟩

/-- **A cut is at a template**: `Base` and `HeadSlots` at the ghosts `BaseG`, the entry's `Layout`,
and the template's own registers, words, aliases, vector registers and regions (data memory, not
wrapping, apart from the others unless both are read-only, outer memory or not data memory at the
entry), with its facts `P`. -/
theorem at2_of_base {i : Nat} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {st : MachineState} (hb : Base c i σ lv tb st) (hL : Layout c) (hg : BaseG c it g)
    (hs : HeadSlots c it st.data.dmem) {C : Cut2} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)}
    {ro born : List Nat} {vregs : List (RegMm × List Sym)} {ret : Nat}
    {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)} (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hborn : ∀ r ∈ born, r ∉ wIdx)
    (hregs : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (C.envAt c.k g st.data))
    (hwords : ∀ w ∈ words, ∀ j < w.n,
      st.data.dmem.get? ((C.envAt c.k g st.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval (C.envAt c.k g st.data)) j))
    (hal : ∀ p ∈ al, p.1.eval (C.envAt c.k g st.data) =
      (C.envAt c.k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hvr : ∀ p ∈ vregs, VecOk (C.envAt c.k g st.data) p.2 (st.data.zmms.get512 p.1))
    (hbnds : ∀ q ∈ bnds, (q.1.eval (C.envAt c.k g st.data)).toNat < q.2)
    (hlabs : ∀ p ∈ labs, (C.envAt c.k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hrs : ∀ r b n, 13 ≤ r → (C.regions g)[r]? = some (b, n) →
      Mapped st.data.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (C.regions g)[r2]? = some (b2, n2) → (r ∉ C.ro ∨ r2 ∉ C.ro) →
        Apart b n b2 n2) ∧
      ∀ j < n, Out c (b + BitVec.ofNat 64 j) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 j) = none)
    (hP : P g st.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st c.rel := by
  subst hC
  set C := Serial.sc i regs words rs al ro born vregs ret labs bnds dty with hCdef
  have hR : ∀ r, r < 13 → (C.regions g)[r]? = (baseRegions c)[r]? := fun r hr ↦
    hg.region_base hr
  -- the environment's regions are the template's
  have hE : (C.envAt c.k g st.data).regions = C.regions g := rfl
  have h0 : (C.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    rw [hE, hR 0 (by decide)]; rfl
  have hbase : ∀ r b, r < 13 → (baseRegions c)[r]? = some b →
      (C.envAt c.k g st.data).base r = b.1 := fun r b hr hb' ↦
    Env.base_eq (n := b.2) (by rw [hE, hR r hr, hb'])
  have hbaseE : ∀ r b, r < 13 → (baseRegions c)[r]? = some b →
      (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base r = b.1 := hbase
  have hlt : ∀ r b n, (C.regions g)[r]? = some (b, n) → r < 13 + rs.length := fun r b n h ↦ by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [Cut.regions, C, Serial.sc, Serial.baseRs] at this
    omega
  have hro : C.ro = Serial.baseRo ++ ro := rfl
  have hborn' : C.born = Serial.baseBorn ++ (List.range rs.length).map (13 + ·) ++ born := rfl
  -- the base region at `r`, as `baseRegions`'
  have hbr : ∀ r b n, r < 13 → (C.regions g)[r]? = some (b, n) →
      (baseRegions c)[r]? = some (b, n) := fun r b n hr h ↦ (hR r hr) ▸ h
  refine ⟨hb.at'.1, hg.fixed, ⟨fun r b n h ↦ ?_, fun r b n h j hj ↦ ?_,
    fun r r' b b' n n' hro' hne h h' ↦ ?_⟩, ?_, hb.sofar.keptRel, ?_, fun r b n h hnb j hj ↦ ?_,
    fun r hr b n h j hj ↦ ?_, hP⟩
  · -- noWrap
    by_cases hr : r < 13
    · exact hL.noWrap _ (List.mem_of_getElem? (hbr r b n hr h))
    · exact (hrs r b n (by omega) h).2.1
  · -- mapped
    by_cases hr : r < 13
    · exact hb.sofar.base_mapped hL _ (List.mem_of_getElem? (hbr r b n hr h)) j hj
    · exact (hrs r b n (by omega) h).1 j hj
  · -- disjoint
    have hro'' : r ∉ C.ro := hro'
    by_cases hr : r < 13
    · by_cases hr' : r' < 13
      · have hw : r ∈ wIdx := wIdx_of r hr fun h ↦ hro'' (hro ▸ List.mem_append_left _ h)
        exact hL.apart r r' (b, n) (b', n') hw hne (hbr r b n hr h) (hbr r' b' n' hr' h')
      · exact ((hrs r' b' n' (by omega) h').2.2.1 r b n hne h (.inr hro'')).symm
    · exact (hrs r b n (by omega) h).2.2.1 r' b' n' (Ne.symm hne) h' (.inl hro'')
  · -- the match
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) hal
      (fun p hp ↦ hvr p hp) (fun q hq ↦ ?_)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hb.at'.2.trans ((eval_ptr h0 8).trans (BitVec.sub_add_cancel _ _)).symm
      · exact hregs p hp
    · have hw' : w ∈ Serial.frameWords ++ Serial.headW ++ Serial.labWords ++ words := hw
      have hb0 : (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base 0 = c.R - 8#64 :=
        hbase 0 _ (by decide) rfl
      have hv : ∀ j, (Sym.var j).eval (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec) = g j :=
        fun _ ↦ rfl
      have hp : ∀ r (o : Int) b, r < 13 → (baseRegions c)[r]? = some b →
          (Sym.ptr r o).eval (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec) =
            b.1 + BitVec.ofInt 64 o := fun r o b hr hb' ↦ by
        show (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base r + _ = _
        rw [hbaseE r b hr hb']
      have hd := hb.saved
      have hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8
          (Kraken.label! l).toBitVec.toNat := fun l hl ↦ (hb.sofar.got.1 l hl).1
      rcases List.mem_append.mp hw' with hw' | hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · -- the pushed registers and the return address
        simp only [Serial.frameWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> rw [hb0, hv]
        · rw [hg.fixed.ret]; exact ret_byte hL hd.2 hj
        · exact frame_byte (hd.1 5 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 4 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 3 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 2 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 1 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 0 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
      · -- the head's slots
        simp only [Serial.headW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> rw [hb0]
        · exact frame_byte hs.ma rfl (by rw [hp 3 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.ra rfl (by rw [hp 4 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.la rfl (by rw [hp 5 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.res rfl (by rw [hp 1 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.pl rfl (by rw [hp 2 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.plan8 rfl (by rw [hv]; exact hg.plan8) hj
        · exact frame_byte hs.plan16 rfl (by rw [hv]; exact hg.plan16) hj
        · exact frame_byte hs.plan40 rfl (by rw [hv]; exact hg.plan40) hj
        · exact frame_byte hs.plan32 rfl (by rw [hv]; exact hg.plan32) hj
        · exact frame_byte hs.links rfl (by rw [hp 3 696 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.g rfl (by rw [hp 3 48 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.prog rfl (by rw [hp 3 728 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.counts rfl (by rw [hp 4 24 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.rows rfl (by rw [hp 4 48 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.inTask rfl (by rw [hv, hg.it]) hj
        · exact frame_byte hs.zero rfl rfl hj
        · exact frame_byte hs.mask rfl rfl hj
        · exact frame_byte hs.anon rfl rfl hj
      · -- the GOT slots
        simp only [Serial.labWords, gotWords, Serial.gotSyms, List.mapIdx_cons, List.mapIdx_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd] at hj ⊢
        · rw [hbaseE 6 _ (by decide) rfl]; exact word_byte (hgot "malloc" (by decide)) rfl hj
        · rw [hbaseE 7 _ (by decide) rfl]; exact word_byte (hgot "free" (by decide)) rfl hj
        · rw [hbaseE 8 _ (by decide) rfl]; exact word_byte (hgot "calloc" (by decide)) rfl hj
        · rw [hbaseE 9 _ (by decide) rfl]; exact word_byte (hgot "bcmp" (by decide)) rfl hj
      · exact hwords w hw' j hj
    · -- the label regions
      have hp' : p ∈ Serial.baseLabels ++ labs := hp
      rcases List.mem_append.mp hp' with hp' | hp'
      swap
      · exact hlabs p hp'
      simp only [Serial.baseLabels, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase 6 _ (by decide) rfl
      · exact hbase 7 _ (by decide) rfl
      · exact hbase 8 _ (by decide) rfl
      · exact hbase 9 _ (by decide) rfl
      · exact hbase 10 _ (by decide) rfl
      · exact hbase 11 _ (by decide) rfl
      · exact hbase 12 _ (by decide) rfl
    · -- the bounds: the spills' and the labels' alignment, the template's own
      have hq : q ∈ Serial.spillAligned ++ bnds := hq
      rcases List.mem_append.mp hq with hq | hq
      · exact spill_ok hg hL h0 (by rw [hE, hR 10 (by decide)]; rfl)
          (by rw [hE, hR 11 (by decide)]; rfl) q hq
      · exact hbnds q hq
  · -- the frame: every byte is in a writable region or outer memory
    intro a ha
    refine absurd ?_ ha
    by_cases hin : InRegions (wrs c) a
    · obtain ⟨w, hw, hin⟩ := hin
      obtain ⟨r, hr, hbr'⟩ := wIdx_of_wrs hw
      have hnw := hL.noWrap w (List.mem_of_getElem? hbr')
      rw [inRange_iff hnw] at hin
      refine .inl ⟨(r, 0, w.2), ?_, w.1, w.2, ?_, by dsimp only; omega, by dsimp only; omega⟩
      · simp only [wIdx, List.mem_cons, List.not_mem_nil, or_false] at hr
        show _ ∈ Serial.writable ++ dty
        refine List.mem_append_left _ ?_
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases hbr' <;> simp [Serial.writable]
      · rw [hE, hR r (wIdx_lt r hr), hbr']
    · exact .inr (.inr (.inl hin))
  · -- outer: the regions not born are the writable ones
    have hr : r < 13 := by
      have := hlt r b n h
      by_contra hr
      exact hnb (hborn' ▸ List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r - 13, List.mem_range.mpr (by omega), by omega⟩)))
    have hw : r ∈ wIdx := wIdx_of r hr fun h' ↦ hnb (hborn' ▸ List.mem_append_left _
      (List.mem_append_left _ (by simpa [Serial.baseBorn, Serial.baseRo] using h')))
    exact not_out_of_wIdx hw (hbr r b n hr h) hj
  · -- born: outer memory, or the template's own
    by_cases hr' : r < 13
    · have hw : r ∉ wIdx := by
        rw [hborn'] at hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · intro hw
            exact not_baseRo_of_wIdx r hw (by simpa [Serial.baseBorn, Serial.baseRo] using hr)
          · obtain ⟨x, -, hx⟩ := List.mem_map.mp hr
            omega
        · exact hborn r hr
      exact .inl (out_of_not_wIdx hL hw (hbr r b n hr' h) hj)
    · exact (hrs r b n (by omega) h).2.2.2 j hj

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {st : MachineState} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
  {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat}
  {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)}

/-- The words of a template at a machine. -/
theorem sc_known {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    {w : Write} (hw : w ∈ C.words) {j : Nat} (hj : j < w.n) :
    st.data.dmem.get? ((C.envAt c.k g st.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval (C.envAt c.k g st.data)) j) :=
  hA.m.known w hw j hj

/-- A word of the frame at `R + o` (region 0's `o + 8`), from a template's word. -/
theorem wordAt_frame {d : DataMem} {env : Env} (h0 : env.base 0 = c.R - 8#64) {o : Nat}
    {x : BitVec 64}
    (h : ∀ j < 8, d.get? (env.base 0 + BitVec.ofNat 64 (o + 8 + j)) = some (Sym.byteOf x j)) :
    WordAt d (c.R + BitVec.ofNat 64 o) 8 x.toNat :=
  wordAt_of_kword fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range, ← h j hj', h0]
    congr 1
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    abel

/-- **A template's frame base and RSP**: region 0 at `R - 8`, RSP `R`. -/
theorem sc_at {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) :
    c.At i st ∧ (C.envAt c.k g st.data).base 0 = c.R - 8#64 := by
  subst hC
  have hb0 : ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).envAt c.k g st.data).base 0 =
      c.R - 8#64 := by
    show ((((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    show g 17 = _
    rw [hA.fixed.base_eq]
    show rspOf c.m0 - BitVec.ofNat 64 2448 = rspOf c.m0 - 2440#64 - 8#64
    rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
    abel
  refine ⟨⟨hA.pc, ?_⟩, hb0⟩
  have := hA.m.regs .rsp (.ptr 0 8) rfl
  rw [show rspOf st.data = st.data.regs.get64 .rsp from rfl, this]
  show ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).envAt c.k g st.data).base 0 +
    BitVec.ofInt 64 8 = _
  rw [hb0]
  exact BitVec.sub_add_cancel _ _

/-- **The frame's saved words** from a template (`Serial.frameWords`). -/
theorem sc_saved {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hL : Layout c) :
    Saved c st.data.dmem := by
  have h0 := (sc_at hA hC).2
  have hw : ∀ w ∈ Serial.frameWords, w ∈ C.words := fun w hw ↦ by
    subst hC; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))
  have hfw : ∀ (o r : Nat), (⟨0, o + 8, 8, .var r⟩ : Write) ∈ Serial.frameWords →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 (g r).toNat := fun o r hm ↦
    wordAt_frame h0 fun j hj ↦ sc_known hA (hw _ hm) hj
  have hreg : ∀ r : Reg64, (g r.idx).toNat = (reg c.m0 r).toNat := fun r ↦ by
    rw [hA.fixed.regs]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [savedRegs, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact (hreg .rbx) ▸ hfw 2392 _ (by simp [Serial.frameWords])
    | 1, _ => exact (hreg .r12) ▸ hfw 2400 _ (by simp [Serial.frameWords])
    | 2, _ => exact (hreg .r13) ▸ hfw 2408 _ (by simp [Serial.frameWords])
    | 3, _ => exact (hreg .r14) ▸ hfw 2416 _ (by simp [Serial.frameWords])
    | 4, _ => exact (hreg .r15) ▸ hfw 2424 _ (by simp [Serial.frameWords])
    | 5, _ => exact (hreg .rbp) ▸ hfw 2432 _ (by simp [Serial.frameWords])
  · have h := hfw 2440 16 (by simp [Serial.frameWords])
    rw [hA.fixed.ret, ← (hL.ret_word).2] at h
    exact h

/-- **A template's cut**, with the cut's `Sofar` and direction flag: `Base`. -/
theorem base_of_at2 {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hL : Layout c)
    {σ : RtState} {lv : List Region} {tb : Option GPowHdr} (hdf : st.data.df = false)
    (hso : Sofar c σ lv tb st.data.dmem) : Base c i σ lv tb st :=
  ⟨(sc_at hA hC).1, hdf, sc_saved hA hC hL, hso⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
