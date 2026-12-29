module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.ArithPart

/-!
# `merge`'s deltas in `segments::run` (x86-64): a bucket's cell and its count

- `dbucket_step` (`2741`): a cell in `held` is done (`cDeltaNext`); one past `used` has the count `0`
  (`cDeltaSub`); any other its page (`cDeltaPage`), the page's bounds check never failing;
- `dpage_step` (`2714`): the cell's address (`cDeltaCell`); `dcell_step` (`2716`): its count.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Over memCell inRange)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)

open ProverX64V3Clmul.Execute.SegWalk (wAgree0 wAgreeOff wAgreeLit)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of shr16 off32 ult32 eq32)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs pageBytes memBytes)

@[expose] public section

section

variable (T : ProverAsm.Model.Segments.RawTable Over) (mm : Mem GPow) (held : Nat × Nat)
  (ctrl : BitVec 64)

/-- At `cDeltaPage`: the cell is off `held` and below `used`; its index (ghost `88`), its page's slot
(ghost `47`). -/
def DPageQ (hd : MemHdrs) (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ DBkt ctrl g G i ∧ inRange held (T.key i) = false ∧
    T.key i < mm.used ∧ g 88 = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 (T.key i)) ∧
    g 47 = hd.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells))

/-- At `cDeltaCell`: the cell's address (ghost `47`). -/
def DCellQ (hd : MemHdrs) (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ DBkt ctrl g G i ∧ inRange held (T.key i) = false ∧
    T.key i < mm.used ∧ g 47 = cellAddr hd.pg (T.key i)

/-- At `cDeltaSub`: memory's count of the cell (ghost `89`). -/
def DSubQ (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ DBkt ctrl g G i ∧ inRange held (T.key i) = false ∧
    g 89 = BitVec.ofNat 64 (memCell mm (T.key i)).count

/-- At `cDeltaNext`: the bucket meets the fifth check. -/
def DNextQ (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ DBkt ctrl g G i ∧
    (inRange held (T.key i) = false → (T.val i).init ≤ (memCell mm (T.key i)).count)

end

end

public section

/-! ## `held`'s tests -/

section

variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
/-- A word's low half, as a number. -/
theorem low32_ofNat (v : Nat) : low .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_low, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **`cmp lo, k`; `ja`**: `k` is below `lo`. -/
theorem cond_lo {a k : Sym} {u v : Nat} {b : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hk : k.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : (SBool.and (.not (.cmp .ult .W32 a k)) (.not (.cmp .eq .W32 a k))).eval E = b) :
    v < u ↔ b = true := by
  subst h
  simp only [SBool.eval, ha, hk]
  rw [ult32 (low32_ofNat u) (low32_ofNat v) hu hv, eq32 (low32_ofNat u) (low32_ofNat v) hu hv]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **`cmp k, hi`; `jb`**: `k` is below `hi`. -/
theorem cond_hi {a k : Sym} {u v : Nat} {b : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hk : k.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : (SBool.cmp .ult .W32 k a).eval E = b) : v < u ↔ b = true := by
  subst h
  simp only [SBool.eval, ha, hk]
  rw [ult32 (low32_ofNat v) (low32_ofNat u) hv hu, decide_eq_true_iff]

end

theorem inRange_iff {r : Nat × Nat} {k : Nat} : inRange r k = true ↔ r.1 ≤ k ∧ k < r.2 := by
  unfold inRange
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
  {m1 : MachineData} {ctrl : BitVec 64} {T : ProverAsm.Model.Segments.RawTable Over}
  {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat} {K : List Nat} {G j0 v i : Nat}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {m : MachineData}

/-! ## The memory now -/

/-- A word of the caller's objects or of the objects' blocks at the scan's start is one now. -/
theorem DeltaAt.objW [ObPin] (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m)
    {y : Region} (hy : y ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, SegRun.runBytes), (c.la, 24)] ++ bl) {o k v : Nat}
    (hw : WordAt m1.dmem (y.1 + BitVec.ofNat 64 o) k v) (ho : o + k ≤ y.2) :
    WordAt m.dmem (y.1 + BitVec.ofNat 64 o) k v := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h.start
  exact wAgreeOff hw (hH.delta_objs h.facts h.wr hy) ho

/-- A full bucket's key and the count the segment found, now. -/
theorem DeltaAt.entry [ObPin] (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m)
    (hi : i ≤ T.mask) (hf : (T.ctrl i).toNat < 0x80) :
    WordAt m.dmem (bucketAt ctrl i) 4 (T.key i) ∧
      WordAt m.dmem (bucketAt ctrl i + 40#64) 4 (T.val i).init := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h.start
  obtain ⟨mp, hO⟩ := h.facts.over
  obtain ⟨h1, -, h3, -⟩ := hO.full i hi hf
  have ha := (hH.delta_tab h.facts h.wr).2 i hi
  exact ⟨wAgree0 h1 ha (by decide), wAgreeLit 40 h3 ha (by decide)⟩

/-- A bucket is apart from a window of a block of the objects. -/
theorem DeltaAt.apart_bl [ObPin]
    (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m)
    (h0 : T.mask ≠ 0) (hi : i ≤ T.mask) {b : BitVec 64} {N x sz : Nat} (hb : (b, N) ∈ bl)
    (hsz : 0 < sz) (hx : x + sz ≤ N) :
    Apart (ctrl - BitVec.ofNat 64 (48 * (i + 1))) 48 (b + BitVec.ofNat 64 x) sz := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h.start
  obtain ⟨hnw, hpw⟩ := hH.objs.1
  have p3 := List.pairwise_append.mp (List.pairwise_append.mp hpw).1
  have hb' := List.mem_append_right [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
    (c.ra, SegRun.runBytes), (c.la, 24)] hb
  have h1 := apart_win (hnw _ (List.mem_append_left _ (List.mem_append_left _ hb'))) hsz hx
    (p3.2.2 _ hb' _ (h.facts.blk h0))
  have h2 := apart_win (hH.tab_noWrap h.facts h0) (off := 48 * (T.mask - i)) (m := 48) (by decide)
    (by unfold ovLen; omega) (apart_swap h1)
  rw [← SegWalk.bucket_base hi] at h2
  exact h2

/-- **A leaf without writes to a template with the bucket's window and one** of `sz` bytes (region 15,
ghost `47`) in a block of the objects (`cDeltaPage`, `cDeltaCell`). -/
theorem to_win2 [ObPin] (hL : Layout c) (hg : BaseG c it g) {A C : Cut2}
    {Q' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q) g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = []) {sz : Nat} {a : Sym}
    (hrs : C.rs = Serial.baseRs ++ [outR, (46, 48), (47, sz)])
    (hal : C.aliases = [outAl, (ovBucket, 14, 48), (a, 15, 0)])
    (hbd : C.bounds = Serial.spillAligned ++ []) (hbo : 14 ∈ C.born ∧ 15 ∈ C.born)
    (hpc : st'.pc = Host.addrOf (c.k + C.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hok : edgeOk2 σ A C 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A C) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (e50 : gOf σ (A.envAt c.k g st.data) 50 = g 50)
    (hSc : DScan T mm held ctrl (gOf σ (A.envAt c.k g st.data)) G j0 v)
    (B : DBkt ctrl (gOf σ (A.envAt c.k g st.data)) G i) {b : BitVec 64} {N x : Nat}
    (hb : (b, N) ∈ bl) (hsz : 0 < sz) (hx : x + sz ≤ N)
    (e47 : gOf σ (A.envAt c.k g st.data) 47 = b + BitVec.ofNat 64 x)
    (ha : a.eval (C.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      gOf σ (A.envAt c.k g st.data) 47)
    (hQ : Q' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q')
      (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have hD := hA.p
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id hD.start
  have h0 := hD.facts.tab.mask_ne hSc.lt
  have hi := (B.facts hSc).2.1
  have hap := hD.apart_bl h0 hi hb hsz hx
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hb14 : (C.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 =
      gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := 48) (show (C.regions _)[14]? = _ by rw [regions_of hg' hrs]; rfl)
  have hb15 : (C.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 15 =
      gOf σ (A.envAt c.k g st.data) 47 :=
    Env.base_eq (n := sz) (show (C.regions _)[15]? = _ by rw [regions_of hg' hrs]; rfl)
  refine delta_next (B := C) hL hg hA hm hmem (rest := [(46, 48), (47, sz)])
    (al := [(ovBucket, 14, 48), (a, 15, 0)]) (bd := []) hrs hal hbd hpc hσ hok hcov e45 e50
    (fresh_rw hg' hrs (fun a ha ↦ ?_) (fun q hq ↦ ?_) fun a b q q' hne ha hb ↦ ?_) (fun q hq ↦ ?_)
    (fun q hq ↦ absurd hq List.not_mem_nil) hQ
  · have ha2 : a < 2 := ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact hbo.1
    · exact hbo.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show WinW c st'.data.dmem _ (gOf σ (A.envAt c.k g st.data) 46) 48
      rw [B.win, e45, hdm]
      exact hD.winBucket hL h0 hi
    · show WinW c st'.data.dmem _ (gOf σ (A.envAt c.k g st.data) 47) sz
      rw [e47, e45, hdm]
      exact (hH.winBlkW hL h176 (.inl hb) hsz hx).kept hD.wr.kept
  · match a, b, hne, ha, hb with
    | 0, 0, h, _, _ => exact absurd rfl h
    | 1, 1, h, _, _ => exact absurd rfl h
    | 0, 1, _, ha, hb =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      show Apart (gOf σ (A.envAt c.k g st.data) 46) 48 (gOf σ (A.envAt c.k g st.data) 47) sz
      rw [B.win, e47]
      exact hap
    | 1, 0, _, ha, hb =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      show Apart (gOf σ (A.envAt c.k g st.data) 47) sz (gOf σ (A.envAt c.k g st.data) 46) 48
      rw [B.win, e47]
      exact apart_swap hap
    | a + 2, _, _, ha, _ => simp at ha
    | _, b + 2, _, _, hb => simp at hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact B.alias hSc rfl hb14
    · show a.eval _ = _ + BitVec.ofInt 64 0
      rw [ha, hb15]
      exact (BitVec.add_zero _).symm

/-! ## The steps -/

/-- The bucket's window's ghost as the leaves compute it. -/
theorem DBkt.win_eq {E : Env} (hSc : DScan T mm held ctrl g G j0 v) (B : DBkt ctrl g G i)
    (hE : E.vars = g) (hb : E.base 14 = g 46) :
    (Sym.bin .sub .W64 (.bin .add .W64 (.var 82) (.var 84)) (.lit 48)).eval E = g 46 := by
  refine (sub_apply64 (ovBucket.eval E) _).trans ?_
  rw [B.alias hSc hE hb, hb]
  exact BitVec.add_sub_cancel _ _

/-- **A bucket** (`2741`): its cell in `held`, done (`kN`); past `used`, its count `0` (`kS`); else its
page (`kP`). -/
theorem dbucket_step [ObPin] (hp : Placed code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaBucket
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
        (DBucketQ T mm held ctrl G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kN : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaNext
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
          (DNextQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaSub
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
          (DSubQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaPage
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
          (DPageQ T mm held ctrl hd G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, B⟩ := id hD.cut
  obtain ⟨hget, hi, hf, -⟩ := B.facts hSc
  have hrs : cDeltaBucket.rs = Serial.baseRs ++ [outR, (46, 48)] := rfl
  have hR := regions_of hg hrs
  have hb0 : (cDeltaBucket.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cDeltaBucket.regions g)[0]? = _ by rw [hR]; rfl)
  have hb14 : (cDeltaBucket.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 48) (show (cDeltaBucket.regions g)[14]? = _ by rw [hR]; rfl)
  -- the loads
  have hkw := (hD.entry hi hf).1
  have hk32 : T.key i < 2 ^ 32 := wordAt4_lt hkw
  have hk64 : T.key i < 2 ^ 64 := Nat.lt_trans hk32 (by norm_num)
  have hk : (Sym.load 14 0 4).eval (cDeltaBucket.envAt c.k g st.data) =
      BitVec.ofNat 64 (T.key i) := load_of hb14 (by
    rw [show g 46 + BitVec.ofNat 64 0 = g 46 from BitVec.add_zero _, B.win]
    exact hkw)
  have hlo : (Sym.load 0 168 4).eval (cDeltaBucket.envAt c.k g st.data) = BitVec.ofNat 64 held.1 :=
    load_of hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 168 = c.R + BitVec.ofNat 64 160 from frame_add c 160]
      exact hD.frame (o := 160) F.lo (by decide))
  have hhi : (Sym.load 0 44 4).eval (cDeltaBucket.envAt c.k g st.data) = BitVec.ofNat 64 held.2 :=
    load_of hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 44 = c.R + BitVec.ofNat 64 36 from frame_add c 36]
      exact hD.frame (o := 36) F.hi (by decide))
  have hl32 := wordAt4_lt F.lo
  have hh32 := wordAt4_lt F.hi
  -- the `Mem`'s words
  have hma : (c.ma, memBytes) ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, SegRun.runBytes), (c.la, 24)] ++ bl := by simp
  have w64 := mem_word hg hA hrs (o := 736) (v := 64) (by decide)
  have w65 := mem_word hg hA hrs (o := 8) (v := 65) (by decide)
  have w66 := mem_word hg hA hrs (o := 16) (v := 66) (by decide)
  have e64 : (Sym.var 64).eval (cDeltaBucket.envAt c.k g st.data) = BitVec.ofNat 64 mm.used := by
    show g 64 = _
    rw [← ofNat_toNat' (g 64), ← w64.2, (hD.objW hma (o := 736) F.used (show 736 + 8 ≤ 768 by decide)).2]
  have e65 : g 65 = hd.pt.ptr := BitVec.eq_of_toNat_eq
    (w65.2.symm.trans (hD.objW hma (o := 8) F.pages.hdr.2 (show 8 + 8 ≤ 768 by decide)).2)
  have e66 : (Sym.var 66).eval (cDeltaBucket.envAt c.k g st.data) = BitVec.ofNat 64 mm.pages := by
    show g 66 = _
    rw [← ofNat_toNat' (g 66), ← w66.2, (hD.objW hma (o := 16) F.pages.len (show 16 + 8 ≤ 768 by decide)).2]
  have hu := wordAt8_lt F.used
  have hpu := wordAt8_lt F.pages.len
  have e46 := B.win_eq hSc (E := cDeltaBucket.envAt c.k g st.data) rfl hb14
  -- off `held`, past `used`: the count `0`
  have sub : ∀ {S : SState} {st' : MachineState},
      Match (cDeltaBucket.envAt c.k g st.data) S st'.data → S.mem = [] →
      st'.pc = Host.addrOf (c.k + cDeltaSub.i) →
      edgeOk2 wDeltaBucket_σ0 cDeltaBucket cDeltaSub 14 S Serial.writable = true →
      inRange held (T.key i) = false → mm.used ≤ T.key i → Eventually (step1 Host.exe) R st' :=
    fun hm hmem hpc hok hin hge ↦ by
    have hSc' : DScan T mm held ctrl (gOf wDeltaBucket_σ0 (cDeltaBucket.envAt c.k g st.data))
        G j0 v := hSc.congr rfl rfl rfl rfl
    have B' : DBkt ctrl (gOf wDeltaBucket_σ0 (cDeltaBucket.envAt c.k g st.data)) G i :=
      B.congr rfl rfl e46
    refine kS _ _ (hg.of_gOf (σ := wDeltaBucket_σ0) (env := cDeltaBucket.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_win (C := cDeltaSub)
      (Q' := DSubQ T mm held ctrl G j0 v i) hL hg hA hm hmem rfl rfl rfl (by decide) hpc (by decide) hok
      wDeltaBucket_cov.1 rfl rfl hSc' B' ⟨hSc', B', hin, ?_⟩)
    rw [memCell_ge hge]
    rfl
  -- off `held`, below `used`: the page
  have page : ∀ {S : SState} {st' : MachineState},
      Match (cDeltaBucket.envAt c.k g st.data) S st'.data → S.mem = [] →
      st'.pc = Host.addrOf (c.k + cDeltaPage.i) →
      edgeOk2 wDeltaBucket_σ1 cDeltaBucket cDeltaPage 14 S Serial.writable = true →
      inRange held (T.key i) = false → T.key i < mm.used → Eventually (step1 Host.exe) R st' :=
    fun hm hmem hpc hok hin hlt ↦ by
    have hpg : T.key i / pageCells < mm.pages :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
    have hcap : T.key i / pageCells < hd.pt.cap.toNat := Nat.lt_of_lt_of_le hpg F.pages.le
    have hc0 : hd.pt.cap ≠ 0 := fun h ↦ by
      rw [h] at hcap
      exact Nat.not_lt_zero _ hcap
    have hblk : (hd.pt.ptr, 8 * hd.pt.cap.toNat) ∈ bl := F.ptIn (by
      rw [VecHdr.block, ite_eq_right hc0]
      exact List.mem_singleton_self _)
    have hSc' : DScan T mm held ctrl (gOf wDeltaBucket_σ1 (cDeltaBucket.envAt c.k g st.data))
        G j0 v := hSc.congr rfl rfl rfl rfl
    have B' : DBkt ctrl (gOf wDeltaBucket_σ1 (cDeltaBucket.envAt c.k g st.data)) G i :=
      B.congr rfl rfl e46
    have e47 : gOf wDeltaBucket_σ1 (cDeltaBucket.envAt c.k g st.data) 47 =
        hd.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells)) := by
      show BinOp.apply .add .W64 (g 65) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32
        ((Sym.load 14 0 4).eval (cDeltaBucket.envAt c.k g st.data)) (BitVec.ofNat 64 16))
        (BitVec.ofNat 64 8)) = _
      rw [hk, shr16 hk32, e65, ProverX64V3Clmul.Trace.add_apply]
      congr 1
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    refine kP _ _ (hg.of_gOf (σ := wDeltaBucket_σ1) (env := cDeltaBucket.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_win2 (C := cDeltaPage)
      (Q' := DPageQ T mm held ctrl hd G j0 v i) hL hg hA hm hmem (sz := 8) rfl rfl rfl (by decide) hpc
      (by decide) hok wDeltaBucket_cov.2.1 rfl rfl hSc' B' hblk (by decide)
      (x := 8 * (T.key i / pageCells)) (by clear hu hk64 hpu; omega) e47 rfl
      ⟨hSc', B', hin, hlt, ?_, e47⟩)
    show UnOp.apply (.zext .W16) .W32
      ((Sym.load 14 0 4).eval (cDeltaBucket.envAt c.k g st.data)) = _
    rw [hk]
  have off1 : T.key i < held.1 → inRange held (T.key i) = false := fun h ↦
    Bool.eq_false_iff.mpr fun h' ↦ by
      have h2 := (inRange_iff.mp h').1
      omega
  have off2 : ¬ T.key i < held.2 → inRange held (T.key i) = false := fun h ↦
    Bool.eq_false_iff.mpr fun h' ↦ h (inRange_iff.mp h').2
  have ltU : ∀ {b : Bool}, (SBool.or (.cmp .ult .W64 (.var 64) (.load 14 0 4))
      (.cmp .eq .W64 (.var 64) (.load 14 0 4))).eval (cDeltaBucket.envAt c.k g st.data) = b →
      (mm.used ≤ T.key i ↔ b = true) := fun h ↦ cond_used e64 hk hu hk64 h
  have noPage : (SBool.cmp .ult .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.var 66)).eval
      (cDeltaBucket.envAt c.k g st.data) = false → T.key i < mm.used → False := fun h hlt ↦ by
    have hpg : T.key i / pageCells < mm.pages :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
    exact absurd ((cond_page e66 hk hpu hk32 (b := true)
      (show (!(SBool.cmp .ult .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.var 66)).eval
        (cDeltaBucket.envAt c.k g st.data)) = true by rw [h]; rfl)).mp hpg) (by decide)
  refine At2.walk hp hA wDeltaBucket
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- below `held`, past `used`
    exact sub hm wDeltaBucket_mem.1 hpc wDeltaBucket_edges.1
      (off1 ((cond_lo hlo hk hl32 hk32 hc.2.1).mpr rfl)) ((ltU hc.1).mpr rfl)
  · -- below `held`, below `used`
    exact page hm wDeltaBucket_mem.2.1 hpc wDeltaBucket_edges.2.1
      (off1 ((cond_lo hlo hk hl32 hk32 hc.2.2.1).mpr rfl))
      (Nat.lt_of_not_le fun h ↦ absurd ((ltU hc.2.1).mp h) (by decide))
  · -- `5094`
    exact (noPage hc.1 (Nat.lt_of_not_le fun h ↦ absurd ((ltU hc.2.1).mp h) (by decide))).elim
  · -- in `held`
    have h1 : T.key i < held.2 := (cond_hi hhi hk hh32 hk32 hc.1).mpr rfl
    have h2 : ¬ T.key i < held.1 := fun h ↦
      absurd ((cond_lo hlo hk hl32 hk32 hc.2.1).mp h) (by decide)
    have hin : inRange held (T.key i) = true := inRange_iff.mpr ⟨Nat.not_lt.mp h2, h1⟩
    have h := delta_next (B := cDeltaNext) (Q' := DNextQ T mm held ctrl G j0 v i) hL hg hA hm
      wDeltaBucket_mem.2.2 (rest := []) (al := []) (bd := []) rfl rfl rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wDeltaBucket_edges.2.2.1 wDeltaBucket_cov.2.2.1 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨hSc.congr rfl rfl rfl rfl, B.congr rfl rfl rfl, fun h ↦ by rw [hin] at h; cases h⟩
    refine kN _ st' (hg.of_gOf (σ := []) (env := cDeltaBucket.envAt c.k g st.data)
      (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl) { h with p := { h.p with wr := ?_ } }
    rw [passed_succ hget]
    exact h.p.wr.skip hin
  · -- past `held`, past `used`
    exact sub hm wDeltaBucket_mem.1 hpc wDeltaBucket_edges.2.2.2.1
      (off2 fun h ↦ absurd ((cond_hi hhi hk hh32 hk32 hc.2.1).mp h) (by decide)) ((ltU hc.1).mpr rfl)
  · -- past `held`, below `used`
    exact page hm wDeltaBucket_mem.2.1 hpc wDeltaBucket_edges.2.2.2.2
      (off2 fun h ↦ absurd ((cond_hi hhi hk hh32 hk32 hc.2.2.1).mp h) (by decide))
      (Nat.lt_of_not_le fun h ↦ absurd ((ltU hc.2.1).mp h) (by decide))
  · -- `5094`
    exact (noPage hc.1 (Nat.lt_of_not_le fun h ↦ absurd ((ltU hc.2.1).mp h) (by decide))).elim

/-- **The page** (`2714`): the cell's address. -/
theorem dpage_step [ObPin] (hp : Placed code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaPage
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        (DPageQ T mm held ctrl hd G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaCell
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DCellQ T mm held ctrl hd G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, B, hin, hlt, h88, h47⟩ := id hD.cut
  have hpg : T.key i / pageCells < mm.pages :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
  have hcap : T.key i / pageCells < hd.pt.cap.toNat := Nat.lt_of_lt_of_le hpg F.pages.le
  have hc0 : hd.pt.cap ≠ 0 := fun h ↦ by
    rw [h] at hcap
    exact Nat.not_lt_zero _ hcap
  have hblk : (hd.pt.ptr, 8 * hd.pt.cap.toNat) ∈ bl := F.ptIn (by
    rw [VecHdr.block, ite_eq_right hc0]
    exact List.mem_singleton_self _)
  have hrs : cDeltaPage.rs = Serial.baseRs ++ [outR, (46, 48), (47, 8)] := rfl
  have hR := regions_of hg hrs
  have hb14 : (cDeltaPage.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 48) (show (cDeltaPage.regions g)[14]? = _ by rw [hR]; rfl)
  have hb15 : (cDeltaPage.envAt c.k g st.data).base 15 = g 47 :=
    Env.base_eq (n := 8) (show (cDeltaPage.regions g)[15]? = _ by rw [hR]; rfl)
  have hw : WordAt st.data.dmem (g 47 + BitVec.ofNat 64 0) 8 (hd.pg (T.key i / pageCells)).toNat := by
    rw [show g 47 + BitVec.ofNat 64 0 = g 47 from BitVec.add_zero _, h47]
    exact hD.objW (List.mem_append_right _ hblk) (F.pages.ptr _ hpg) (by
      show 8 * (T.key i / pageCells) + 8 ≤ 8 * hd.pt.cap.toNat
      omega)
  refine At2.walk hp hA wDeltaPage ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e46 := B.win_eq hSc (E := cDeltaPage.envAt c.k g st.data) rfl hb14
  have hSc' : DScan T mm held ctrl (gOf wDeltaPage_σ0 (cDeltaPage.envAt c.k g st.data)) G j0 v :=
    hSc.congr rfl rfl rfl rfl
  have B' : DBkt ctrl (gOf wDeltaPage_σ0 (cDeltaPage.envAt c.k g st.data)) G i := B.congr rfl rfl e46
  have e47 : gOf wDeltaPage_σ0 (cDeltaPage.envAt c.k g st.data) 47 = cellAddr hd.pg (T.key i) := by
    show BinOp.apply .add .W64 ((Sym.load 15 0 8).eval (cDeltaPage.envAt c.k g st.data))
      (BinOp.apply .shl .W32 (g 88) (BitVec.ofNat 64 5)) = _
    rw [load_of hb15 hw, h88, off32, ofNat_toNat', ProverX64V3Clmul.Trace.add_apply]
    rfl
  exact kC _ st' (hg.of_gOf (σ := wDeltaPage_σ0) (env := cDeltaPage.envAt c.k g st.data)
    (by decide) fun _ ↦ rfl) (to_win2 (C := cDeltaCell)
    (Q' := DCellQ T mm held ctrl hd G j0 v i) hL hg hA hm wDeltaPage_mem (sz := 32) rfl rfl rfl (by decide)
    hpc (by decide) wDeltaPage_edges wDeltaPage_cov rfl rfl hSc' B' (F.pgIn _ hpg) (by decide)
    (x := cellBytes * (T.key i % pageCells)) (by
      show cellBytes * (T.key i % pageCells) + 32 ≤ cellBytes * pageCells
      unfold cellBytes pageCells
      omega) e47 rfl ⟨hSc', B', hin, hlt, e47⟩)

/-- **The cell's count** (`2716`). -/
theorem dcell_step [ObPin] (hp : Placed code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaCell
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        (DCellQ T mm held ctrl hd G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaSub
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DSubQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, B, hin, hlt, h47⟩ := id hD.cut
  have hpg : T.key i / pageCells < mm.pages :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
  have hrs : cDeltaCell.rs = Serial.baseRs ++ [outR, (46, 48), (47, 32)] := rfl
  have hR := regions_of hg hrs
  have hb14 : (cDeltaCell.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 48) (show (cDeltaCell.regions g)[14]? = _ by rw [hR]; rfl)
  have hb15 : (cDeltaCell.envAt c.k g st.data).base 15 = g 47 :=
    Env.base_eq (n := 32) (show (cDeltaCell.regions g)[15]? = _ by rw [hR]; rfl)
  have hw : WordAt st.data.dmem (g 47 + BitVec.ofNat 64 24) 4 (mm.cells (T.key i)).count := by
    have h := (F.pages.cell _ (Nat.lt_of_lt_of_le hlt F.usedLe)).count
    rw [h47]
    unfold cellAddr at h ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h ⊢
    refine hD.objW (List.mem_append_right _ (F.pgIn _ hpg)) h ?_
    show cellBytes * (T.key i % pageCells) + 24 + 4 ≤ cellBytes * pageCells
    unfold cellBytes pageCells
    omega
  refine At2.walk hp hA wDeltaCell ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hSc' : DScan T mm held ctrl (gOf wDeltaCell_σ0 (cDeltaCell.envAt c.k g st.data)) G j0 v :=
    hSc.congr rfl rfl rfl rfl
  have B' : DBkt ctrl (gOf wDeltaCell_σ0 (cDeltaCell.envAt c.k g st.data)) G i :=
    B.congr rfl rfl (B.win_eq hSc (E := cDeltaCell.envAt c.k g st.data) rfl hb14)
  refine kS _ st' (hg.of_gOf (σ := wDeltaCell_σ0) (env := cDeltaCell.envAt c.k g st.data)
    (by decide) fun _ ↦ rfl) (to_win (C := cDeltaSub)
    (Q' := DSubQ T mm held ctrl G j0 v i) hL hg hA hm wDeltaCell_mem rfl rfl rfl (by decide) hpc
    (by decide) wDeltaCell_edges wDeltaCell_cov rfl rfl hSc' B' ⟨hSc', B', hin, ?_⟩)
  rw [memCell_lt hlt]
  exact load_of hb15 hw

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
