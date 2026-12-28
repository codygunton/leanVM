module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap

/-!
# `merge`'s links in `segments::run` (x86-64): from the machine to a template

The links' templates (`lk`, `Merge.LinksCuts`) are reached from facts about the machine, not from the template
before (`at2_of_base`): a cut of the loop is proved from what the machine holds there.

- `WinL`: a window that may be written, also apart from `memcpy`'s GOT slot and `.LCPI485_2`; `win_live`: a
  window of a live block of the call, not the outputs'; `win_stat`: a window of read-only bytes;
- `LkFacts`: what every template of the links asks of the machine; `lkG` its ghosts;
- `at_lk`: the machine at a template `lk`, given its registers, its windows and its facts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr get?_of_wordAt byteOf_eq' inRange_off0)

open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange ofNat_toNat')

open ProverX64V3Clmul.Execute.ExecOnce (runRoData segRunFrame)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

@[expose] public section

variable [Kraken.Labels]

/-- **A window that may be written** on the links' way: `WinW`, apart from `memcpy`'s GOT slot and from
`.LCPI485_2`. -/
structure WinL (c : Ctx) (d : DataMem) (o b : BitVec 64) (sz : Nat) : Prop where
  win : WinW c d o b sz
  got : Apart b sz (gotAddr "memcpy") 8
  step : Apart b sz (addrOf stepLabel) 16

/-- **Output `j`'s window** at `o`. -/
structure ObjW (c : Ctx) (d : DataMem) (o : BitVec 64) : Prop where
  map : Mapped d o 584
  noWrap : NoWrap o 584
  base : ∀ r ∈ Top.baseRegions c, Apart o 584 r.1 r.2
  out : ∀ i < 584, Out c (o + BitVec.ofNat 64 i)

/-- **The links' ghosts** at memory `d`: output `j` at `o`, memory's links at `ctrl` with mask `m`, the windows'
(`46` to `48`) and the cuts' own (`70` to `89`) from `e`, the words `mw` reads from memory. -/
def lkOwn (d : DataMem) (o ma ctrl : BitVec 64) (m : Nat) (e : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k = 46 ∨ k = 47 ∨ k = 48 ∨ 70 ≤ k ∧ k < 90 then e k
  else if k = 90 then ctrl else if k = 91 then BitVec.ofNat 64 m
  else if k = 95 then gotAddr "memcpy" else if k = 96 then addrOf stepLabel
  else headOwn d o ma 0 k

/-- The template's ghosts. -/
def lkG (c : Ctx) (it : BitVec 64) (d : DataMem) (o ctrl : BitVec 64) (m : Nat) (e : Nat → BitVec 64) :
    Nat → BitVec 64 := baseGhosts c it (lkOwn d o c.ma ctrl m e)

end

@[expose] public section

/-- **What every template of the links asks of the machine** at directive `i`: `Base`, the loop's slots, output
`j` at `o` (the frame's word `176`), memory's links' control bytes and mask, `memcpy`'s GOT slot and
`.LCPI485_2`. -/
structure LkFacts [Host] (c : Ctx) (i : Nat) (σ : RtState) (lv : List Region) (tb : Option GPowHdr)
    (it o ctrl : BitVec 64) (m : Nat) (st : MachineState) : Prop where
  base : Base c i σ lv tb st
  slots : HeadSlots c it st.data.dmem
  h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat
  obj : ObjW c st.data.dmem o
  mem : Mapped st.data.dmem c.ma 768
  ctrlW : WordAt st.data.dmem (c.ma + BitVec.ofNat 64 696) 8 ctrl.toNat
  maskW : WordAt st.data.dmem (c.ma + BitVec.ofNat 64 704) 8 m
  got : WinOk c st.data.dmem o (gotAddr "memcpy") 8
  step : WinOk c st.data.dmem o (addrOf stepLabel) 16
  stepAl : (addrOf stepLabel).toNat % 16 = 0

end

public section

section

variable [Kraken.Labels] {c : Ctx} {it o ctrl : BitVec 64} {d d' : DataMem} {m : Nat}
  {e : Nat → BitVec 64}

/-- A ghost of a window or of a cut's own. -/
theorem lkG_e {k : Nat} (hk : k = 46 ∨ k = 47 ∨ k = 48 ∨ 70 ≤ k ∧ k < 90) : lkG c it d o ctrl m e k = e k := by
  rw [lkG, baseGhosts_own (by omega), lkOwn]
  simp only [hk, ↓reduceIte]

theorem lkG_90 : lkG c it d o ctrl m e 90 = ctrl := by
  rw [lkG, baseGhosts_own (by decide)]; simp [lkOwn]

theorem lkG_91 : lkG c it d o ctrl m e 91 = BitVec.ofNat 64 m := by
  rw [lkG, baseGhosts_own (by decide)]; simp [lkOwn]

theorem lkG_95 : lkG c it d o ctrl m e 95 = gotAddr "memcpy" := by
  rw [lkG, baseGhosts_own (by decide)]; simp [lkOwn]

theorem lkG_96 : lkG c it d o ctrl m e 96 = addrOf stepLabel := by
  rw [lkG, baseGhosts_own (by decide)]; simp [lkOwn]

theorem lkG_45 : lkG c it d o ctrl m e 45 = o := by
  rw [lkG, baseGhosts_own (by decide)]; simp [lkOwn, headOwn]

/-- The ghosts of the words `mw` reads. -/
theorem lkG_mw {k : Nat} (hk : k ∈ [51, 52, 53, 54, 55, 64, 65, 66]) :
    lkG c it d o ctrl m e k = headOwn d o c.ma 0 k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [lkG, baseGhosts_own (by decide)] <;> simp [lkOwn]

theorem WinL.kept {b : BitVec 64} {sz : Nat} (h : WinL c d o b sz) (hk : Kept d d') : WinL c d' o b sz :=
  ⟨⟨h.win.ok.kept hk, h.win.base⟩, h.got, h.step⟩

theorem ObjW.kept (h : ObjW c d o) (hk : Kept d d') : ObjW c d' o :=
  ⟨fun i hi ↦ hk _ (h.map i hi), h.noWrap, h.base, h.out⟩

end

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {ob : BitVec 64} {N0 : Nat}

/-! ## Windows of the call's blocks -/

/-- A live block is apart from what the call writes. -/
theorem wrs_live (hso : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) :
    ∀ w ∈ wrs c, Apart w.1 w.2 x.1 x.2 := fun w hw ↦ by
  obtain ⟨-, hnw, -, -, hpos, -⟩ := hso.apart.2.2 x hx
  have hw' : w = (c.R - 8#64, 2456) ∨ w ∈ objRegions c := by
    simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    exact hw
  rcases hw' with rfl | hw'
  · exact apart_of_inRange (show 0 < 2456 by decide) hpos fun q h1 h2 ↦
      not_inRange_both (hso.stackLive x hx) hnw hso.stack_noWrap h2 (hso.frame_stack h1)
  · exact hso.objsLive w hw' x hx

/-- **A window of a live block of the call**, not the block that holds output `j`. -/
theorem win_live (hL : Layout c) (hso : Sofar c σ lv tb d) {b : BitVec 64} {N : Nat}
    (hb : (b, N) ∈ lv) (hob : (ob, N0) ∈ lv) (hne : (b, N) ≠ (ob, N0)) {x0 : Nat}
    (h0 : x0 + 584 ≤ N0) {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ N) :
    WinL c d (ob + BitVec.ofNat 64 x0) (b + BitVec.ofNat 64 x) sz := by
  have hlive := hso.live_of_lv hb
  have hwrs := wrs_live hso hlive
  have hw := win_of_live hL hso hb hlive hwrs hsz hx
  obtain ⟨-, nwB, -, -, hpos, -⟩ := hso.apart.2.2 _ hlive
  have nwO : NoWrap ob N0 := (hso.apart.2.2 _ (hso.live_of_lv hob)).2.1
  have hap : Apart b N ob N0 := apart_of_ne hso.apart.2.1 hlive (hso.live_of_lv hob) hne
  refine ⟨⟨⟨hw.1, hw.2.1, fun r hr ↦ apart_win nwB hsz hx (apart_swap (hwrs r hr)), hw.2.2.2,
    apart_win nwB hsz hx (apart_swap (apart_win nwO (by decide) h0 (apart_swap hap)))⟩, hw.2.2.1⟩,
    apart_win nwB hsz hx (apart_of_not_inRange hpos (by decide) fun i hi hin ↦
      hso.got.2.1 _ hlive "memcpy" (by decide) i hi hin),
    apart_win nwB hsz hx (apart_of_not_inRange hpos (by decide) fun i hi hin ↦
      hso.lv_not_runRo hL hb (q := (stepLabel, _)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)) hi hin)⟩

/-- **Output `j`'s window** in the outputs' block. -/
theorem win_obj (hL : Layout c) (hso : Sofar c σ lv tb d) (hob : (ob, N0) ∈ lv) {x0 : Nat}
    (h0 : x0 + 584 ≤ N0) : ObjW c d (ob + BitVec.ofNat 64 x0) := by
  have hlive := hso.live_of_lv hob
  have hw := win_of_live hL hso hob hlive (wrs_live hso hlive) (show 0 < 584 by decide) h0
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- **A window of bytes the call does not write** itself: data memory off the call's stack, none it writes
(`Wable`). -/
theorem win_stat (hso : Sofar c σ lv tb d) (hob : (ob, N0) ∈ lv) {x0 : Nat} (h0 : x0 + 584 ≤ N0)
    {b : BitVec 64} {sz : Nat} (hsz : 0 < sz) (hnw : NoWrap b sz)
    (hq : ∀ q, InRange b sz q → (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
      ¬ Wable c lv q) : WinOk c d (ob + BitVec.ofNat 64 x0) b sz := by
  have off : ∀ q, InRange b sz q → ∀ r ∈ wrs c, ¬ InRange r.1 r.2 q := fun q h r hr hin ↦ by
    obtain ⟨-, h3, h4⟩ := hq q h
    have hr' : r = (c.R - 8#64, 2456) ∨ r ∈ objRegions c := by
      simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr
    rcases hr' with rfl | hr'
    · exact h3 (hso.frame_stack hin)
    · exact h4 (.inr ⟨r, List.mem_append_left _ hr', hin⟩)
  have hpos : ∀ r ∈ wrs c, 0 < r.2 := fun r hr ↦ by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  have hlt : N0 < 2 ^ 64 := lt_of_lt_of_le (hso.apart.2.2 _ (hso.live_of_lv hob)).2.2.2.1 (by norm_num)
  refine ⟨fun k hk ↦ (hq _ (inRange_off0 hk)).1, hnw, fun r hr ↦
    apart_of_inRange hsz (hpos r hr) fun q h1 h2 ↦ off q h1 r hr h2,
    fun k hk ⟨r, hr, hin⟩ ↦ off _ (inRange_off0 hk) r hr hin,
    apart_of_inRange hsz (show 0 < 584 by decide) fun q h1 h2 ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h2
  exact (hq _ h1).2.2 (.inr ⟨_, List.mem_append_right _ hob, inRange_win (x := ob) hlt h0 hk⟩)

/-- A window of read-only bytes. -/
theorem win_ro (hso : Sofar c σ lv tb d) (hob : (ob, N0) ∈ lv) {x0 : Nat} (h0 : x0 + 584 ≤ N0)
    {b : BitVec 64} {sz : Nat} (hsz : 0 < sz) (hnw : NoWrap b sz)
    (hro : ∀ q, InRange b sz q → RoByte c q) : WinOk c d (ob + BitVec.ofNat 64 x0) b sz :=
  win_stat hso hob h0 hsz hnw fun q hin ↦ (hso.ro_quiet (hro q hin)).2

/-- `memcpy`'s GOT slot. -/
theorem win_got (hso : Sofar c σ lv tb d) (hob : (ob, N0) ∈ lv) {x0 : Nat} (h0 : x0 + 584 ≤ N0) :
    WinOk c d (ob + BitVec.ofNat 64 x0) (gotAddr "memcpy") 8 := by
  have hm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨hw, hnw, -⟩ := hso.got.1 _ hm
  refine win_stat hso hob h0 (by decide) hnw fun q hin ↦ ?_
  obtain ⟨k, hk, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
  exact ⟨hw.1 k hk, hso.rtPre.2.2.2.2.2 _ hm k hk, fun h ↦ (hso.wOk _ h).2.2.2.1 _ hm k hk rfl⟩

/-- `.LCPI485_2`. -/
theorem win_step (hso : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hob : (ob, N0) ∈ lv) {x0 : Nat}
    (h0 : x0 + 584 ≤ N0) : WinOk c d (ob + BitVec.ofNat 64 x0) (addrOf stepLabel) 16 ∧
      (addrOf stepLabel).toNat % 16 = 0 ∧
      BytesAt d (addrOf stepLabel) [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255] := by
  have hm : ((stepLabel, [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]) :
      Label × List UInt8) ∈ runRoData :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hA, hby, hal⟩ := henv.runRo _ hm
  exact ⟨win_ro hso hob h0 (by decide) hA.2.1 fun q hin ↦ .inl ⟨(addrOf stepLabel, 16),
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)), hin⟩, hal, hby⟩

/-! ## The template -/

/-- **The machine at a template of the links**: from `LkFacts`, the template's registers, aliases, vector
registers, bounds and labels at the ghosts `lkG`, and its windows (`e`'s values): each apart from what the
call writes (`WinOk`), a writable one from every other region too (`WinL`, `hWW`). -/
theorem at_lk (hL : Layout c) {i : Nat} {it o ctrl : BitVec 64} {m : Nat} (hm64 : m < 2 ^ 64)
    {st : MachineState} (F : LkFacts c i σ lv tb it o ctrl m st) (e : Nat → BitVec 64) {C : Cut2}
    {regs : List (Reg64 × Sym)} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro : List Nat}
    {bnds : List (Sym × Nat)} {vregs : List (RegMm × List Sym)} {labs : List (Label × Nat)}
    {dirty : List (Nat × Nat × Nat)} {ret : Nat}
    (hC : C = lk i regs rs al ro bnds vregs labs dirty ret) (hrs : ∀ q ∈ rs, q.1 = 46 ∨ q.1 = 47 ∨ q.1 = 48)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hregs : ∀ p ∈ regs, st.data.regs.get64 p.1 =
      p.2.eval (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data))
    (hal : ∀ p ∈ al, p.1.eval (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data) =
      (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hvr : ∀ p ∈ vregs, VecOk (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data) p.2
      (st.data.zmms.get512 p.1))
    (hbnds : ∀ q ∈ bnds, (q.1.eval (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data)).toNat < q.2)
    (hlabs : ∀ p ∈ labs, (C.envAt c.k (lkG c it st.data.dmem o ctrl m e) st.data).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec)
    (hW : ∀ n q, rs[n]? = some q → WinOk c st.data.dmem o (e q.1) q.2 ∧
      (16 + n ∉ ro → WinL c st.data.dmem o (e q.1) q.2))
    (hWW : ∀ n n' q q', n ≠ n' → rs[n]? = some q → rs[n']? = some q' → 16 + n ∉ ro →
      Apart (e q.1) q.2 (e q'.1) q'.2)
    (hP : P (lkG c it st.data.dmem o ctrl m e) st.data) :
    BaseG c it (lkG c it st.data.dmem o ctrl m e) ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH C P (lkG c it st.data.dmem o ctrl m e) st c.rel := by
  set d := st.data.dmem with hd
  set g := lkG c it d o ctrl m e with hgdef
  have hg : BaseG c it g := baseG_baseGhosts c it _
  subst hC
  have hR : (lk i regs rs al ro bnds vregs labs dirty ret).regions g =
      Top.baseRegions c ++ ((o, 584) :: (gotAddr "memcpy", 8) :: (addrOf stepLabel, 16) ::
        rs.map fun q ↦ (g q.1, q.2)) := by
    have h := regions_of hg (C := lk i regs rs al ro bnds vregs labs dirty ret)
      (rest := [outR, (95, 8), (96, 16)] ++ rs) rfl
    rw [h, List.map_append]
    show _ ++ ([(g 45, 584), (g 95, 8), (g 96, 16)] ++ _) = _
    rw [hgdef, lkG_45, lkG_95, lkG_96]
    rfl
  -- a region of the template
  have hc : ∀ r b n, ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[r]? = some (b, n) →
      (r < 13 ∧ (Top.baseRegions c)[r]? = some (b, n)) ∨ (r = 13 ∧ b = o ∧ n = 584) ∨
      (r = 14 ∧ b = gotAddr "memcpy" ∧ n = 8) ∨ (r = 15 ∧ b = addrOf stepLabel ∧ n = 16) ∨
      ∃ x q, r = 16 + x ∧ rs[x]? = some q ∧ b = e q.1 ∧ n = q.2 := fun r b n h ↦ by
    rw [hR] at h
    by_cases h13 : r < 13
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at h
      exact .inl ⟨h13, h⟩
    rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length] at h
    obtain ⟨y, rfl⟩ : ∃ y, r = 13 + y := ⟨r - 13, by omega⟩
    rw [Nat.add_sub_cancel_left] at h
    match y, h with
    | 0, h =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 1, h =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    | 2, h =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    | x + 3, h =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_map] at h
      obtain ⟨q, hq, h'⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      refine .inr (.inr (.inr (.inr ⟨x, q, by omega, hq, ?_, rfl⟩)))
      rw [hgdef, lkG_e]
      have := hrs q (List.mem_of_getElem? hq)
      omega
  have hro : ∀ {r}, r ∈ (lk i regs rs al ro bnds vregs labs dirty ret).ro ↔
      r ∈ Serial.baseRo ∨ r = 14 ∨ r = 15 ∨ r ∈ ro := fun {r} ↦ by
    show r ∈ Serial.baseRo ++ ([14, 15] ++ ro) ↔ _
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  have hbR : ∀ r ∈ Serial.baseRo, r < 13 := by decide
  -- a read-only region is apart from the writable ones
  have roA : ∀ {b : BitVec 64} {n : Nat}, WinOk c d o b n →
      (∀ x q, rs[x]? = some q → 16 + x ∉ ro → Apart b n (e q.1) q.2) → ∀ r2 b2 n2,
      ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[r2]? = some (b2, n2) →
      r2 ∉ (lk i regs rs al ro bnds vregs labs dirty ret).ro → Apart b n b2 n2 := by
    intro b n W hx r2 b2 n2 h2 hr2
    rw [hro] at hr2
    push Not at hr2
    rcases hc r2 b2 n2 h2 with ⟨h, h'⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨x, q, rfl, hq, rfl, rfl⟩
    · exact W.wrs _ (wrs_of_wIdx (wIdx_of r2 h hr2.1) h')
    · exact W.obj
    · exact absurd h hr2.2.1
    · exact absurd h hr2.2.2.1
    · exact hx x q hq hr2.2.2.2
  have outI : ∀ {b : BitVec 64} {n : Nat}, WinOk c d o b n → ∀ j < n, Out c (b + BitVec.ofNat 64 j) ∨
      c.m0.dmem.get? (b + BitVec.ofNat 64 j) = none := fun W j hj ↦ .inl (W.out j hj)
  have hb0 : ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[0]? = _ by
      rw [hR]; rfl)
  have hb3 : ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 3 = c.ma :=
    Env.base_eq (n := 768) (show ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[3]? = _ by
      rw [hR]; rfl)
  have hb13 : ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 13 = o :=
    Env.base_eq (n := 584) (show ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[13]? = _ by
      rw [hR]; rfl)
  have hb14 : ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 14 =
      gotAddr "memcpy" :=
    Env.base_eq (n := 8) (show ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[14]? = _ by
      rw [hR]; rfl)
  have hb15 : ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 15 =
      addrOf stepLabel :=
    Env.base_eq (n := 16) (show ((lk i regs rs al ro bnds vregs labs dirty ret).regions g)[15]? = _ by
      rw [hR]; rfl)
  have hv : ∀ j, (Sym.var j).eval ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data) =
      g j := fun _ ↦ rfl
  refine ⟨hg, at2_of_base
    (C := lk i regs rs al ro bnds vregs labs dirty ret) F.base hL hg F.slots (words := lkW) (rs := [outR, (95, 8),
        (96, 16)] ++ rs)
    (al := outAl :: al) (ro := [14, 15] ++ ro) (born := [])
    (labs := [(gotLabel "memcpy", 14), (stepLabel, 15)] ++ labs) (bnds := alignFact 15 16 :: bnds) rfl
    (fun r hr ↦ absurd hr List.not_mem_nil) hregs ?_ ?_ hvr ?_ ?_ ?_ hP⟩
  · -- the words
    intro w hw k hk
    have hmo := F.obj.map
    simp only [lkW, mw, outW, memW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
      dsimp only at hk ⊢
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
    · rw [hb3, show mlCtrl = Sym.var 90 from rfl, hv, hgdef, lkG_90, BitVec.ofNat_add, ← BitVec.add_assoc,
        get?_of_wordAt F.ctrlW hk, byteOf_eq']
    · rw [hb3, show mlMask = Sym.var 91 from rfl, hv, hgdef, lkG_91, BitVec.ofNat_add, ← BitVec.add_assoc,
        get?_of_wordAt F.maskW hk, byteOf_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64]
    · rw [hb14]
      exact word_byte (F.base.sofar.got.1 "memcpy" (by decide)).1 rfl hk
  · -- the aliases
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · show ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).load 0 (176 + 8) 8 =
        ((lk i regs rs al ro bnds vregs labs dirty ret).envAt c.k g st.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load hb0 F.h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero]
    · exact hal q hq
  · -- the bounds
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact align16 (by rw [hb15]; exact F.stepAl)
    · exact hbnds q hq
  · -- the labels
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hb14
      · exact hb15
    · exact hlabs q hq
  · -- the regions
    intro r b n hr hrb
    rcases hc r b n hrb with ⟨h, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨x, q, rfl, hq, rfl, rfl⟩
    · omega
    · refine ⟨F.obj.map, F.obj.noWrap, fun r2 b2 n2 hne h2 _ ↦ ?_, fun k hk ↦ .inl (F.obj.out k hk)⟩
      rcases hc r2 b2 n2 h2 with ⟨-, h'⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨y, q', -, hq', rfl, rfl⟩
      · exact F.obj.base _ (List.mem_of_getElem? h')
      · exact absurd h hne
      · exact apart_swap F.got.obj
      · exact apart_swap F.step.obj
      · exact apart_swap (hW y q' hq').1.obj
    · exact ⟨F.got.map, F.got.noWrap, fun r2 b2 n2 _ h2 h ↦ roA F.got
        (fun y q' hq' hy ↦ apart_swap ((hW y q' hq').2 hy).got) r2 b2 n2 h2
        (h.resolve_left fun h ↦ h (hro.mpr (.inr (.inl rfl)))), outI F.got⟩
    · exact ⟨F.step.map, F.step.noWrap, fun r2 b2 n2 _ h2 h ↦ roA F.step
        (fun y q' hq' hy ↦ apart_swap ((hW y q' hq').2 hy).step) r2 b2 n2 h2
        (h.resolve_left fun h ↦ h (hro.mpr (.inr (.inr (.inl rfl))))), outI F.step⟩
    · obtain ⟨W, W'⟩ := hW x q hq
      refine ⟨W.map, W.noWrap, fun r2 b2 n2 hne h2 h ↦ ?_, outI W⟩
      by_cases hx : 16 + x ∈ ro
      · exact roA W (fun y q' hq' hy ↦ apart_swap (hWW y x q' q (fun e ↦ hy (e ▸ hx)) hq' hq hy)) r2 b2 n2 h2
          (h.resolve_left fun h ↦ h (hro.mpr (.inr (.inr (.inr hx)))))
      · have WL := W' hx
        rcases hc r2 b2 n2 h2 with ⟨-, h'⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
          ⟨y, q', rfl, hq', rfl, rfl⟩
        · exact WL.win.base _ (List.mem_of_getElem? h')
        · exact W.obj
        · exact WL.got
        · exact WL.step
        · exact hWW x y q q' (fun e ↦ hne (by rw [e])) hq hq' hx

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
