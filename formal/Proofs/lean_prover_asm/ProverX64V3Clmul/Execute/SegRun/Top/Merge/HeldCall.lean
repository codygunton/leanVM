module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldArgs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldStep

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the arguments' map

From `cHeld0` (`2528`) with the seeds checked (`HeldP`), output `j` not the last: `held`'s ends go to
the frame's words `160` and `36`, and `Prediction::args(b)` returns its map at the frame's `1024`
(`held0_args`, `cArgsRet` with `MapP`), or the run stops.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount predArgs)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt)

open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame cellTableBlock SeedTableAt
  emptyGroupLabel)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

@[expose] public section

/-- **`Prediction::args(b)`'s map in the frame**: `SeedsP`'s facts with the map's block `mb` (none for
hashbrown's static empty table) beside the function's, the map at the frame's `1024` and its control
bytes, mask and items in the ghosts `67` to `69`; the earlier checks; `held`'s ends in the frame;
the next output's address at the frame's word `936`. -/
def MapP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧ HeadOk c p n j yp ∧
    SeedsOk c p n j yp ∧ WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧
    WordAt m.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat ∧ HeldW c p n j yp m.dmem ∧
    ∃ (σ' : RtState) (ab mb : List Region) (ctrl : BitVec 64) (T : RawTable Nat Cell),
      HeadB c s t yp p n j es' bl own (ab ++ mb) σ' tb m.dmem ∧
      AEnd c p (bnd n c.threads j) ab m.dmem ∧ LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
      (∀ b ∈ ab ++ mb, ∀ q, InRange b.1 b.2 q → XbOff c tb q) ∧
      SeedTableAt m.dmem (c.R + 1024#64) ctrl T (seedMap (predArgs p (bnd n c.threads j))) ∧
      ((T.mask = 0 ∧ T.items = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ mb = []) ∨
        (3 ≤ T.mask ∧ mb = [cellTableBlock ctrl T.mask])) ∧
      g 67 = ctrl ∧ g 68 = BitVec.ofNat 64 T.mask ∧ g 69 = BitVec.ofNat 64 T.items

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **Output `j`'s `next`** (`held`), the output at the frame's word `176`. -/
theorem HeadB.nextAt [ObPin] {xb : List Region} {σ : RtState} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o : BitVec 64}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) :
    ∃ nx : Nat × Nat, WordAt d (o + 528#64) 4 nx.1 ∧ WordAt d (o + 532#64) 4 nx.2 ∧
      (j + 1 ≠ segmentCount n c.threads → ∀ d', WordAt d' (c.R + 160#64) 4 nx.1 →
        WordAt d' (c.R + 36#64) 4 nx.2 → EndW c p (bnd n c.threads j) d' → HeldW c p n j yp d') := by
  obtain ⟨s', gs, w, g, ob, obl, hrs, -, hgj, -, -, -, hoth, -, -, -, -, -, -, h176'⟩ := hH.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have ho := hoth j g hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, -⟩, -⟩ := ho
  obtain ⟨h1, h2⟩ := hO.seg.next
  rw [BitVec.add_assoc] at h1 h2
  refine ⟨g.2.1.next, h1, h2, fun hne d' k1 k2 ke ↦ ⟨ke, fun s2 gs2 g2 hrs2 hg2 ↦ ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hgj.symm.trans hg2)
  have hl : lastOf j gs.length = false := by
    unfold lastOf
    rw [runSegs_len hrs]
    exact Bool.eq_false_iff.mpr fun h ↦ hne (Nat.beq_eq.mp h)
  rw [hl]
  exact ⟨k1, k2⟩

/-- The call's ghosts but the map's words are the cut's. -/
private theorem gMap_keep {E : Env} {d : MachineData} {i : Nat} (h1 : i ≠ 67) (h2 : i ≠ 68)
    (h3 : i ≠ 69) :
    gC [] [] [(0, 1032, 67), (0, 1040, 68), (0, 1056, 69)] E d i = E.vars i := by
  have hn : [(0, 1032, 67), (0, 1040, 68), (0, 1056, 69)].find?
      (fun q : Nat × Nat × Nat ↦ q.2.2 == i) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp at he <;> omega
  simp only [gC, hn, List.find?_nil]
  rfl

/-- **The fourth check's map** (`2528` to `2543`), output `j` not the last: `Prediction::args(b)`'s
contract from `HeadB` (`HeadB.argsPre`, `HeadB.argsPost`); a stop of the call stops the run (`hR`). -/
theorem held0_args [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hargs : ArgsSpec c.rt (c.S + WalkMem.walkFrame - argsFrame)) (hg : BaseG c it g)
    (hne : j + 1 ≠ segmentCount n c.threads)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0
      (HeldP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (hR : ∀ st', AllocAbort st' → R st')
    (kM : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cArgsRet (MapP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR0 : cHeld0.regions g = Top.baseRegions c ++ [(g 45, 584)] := regions_of hg (rest := [outR]) rfl
  have hreg0 : (cHeld0.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  have hreg13 : (cHeld0.regions g)[13]? = some (g 45, 584) := by rw [hR0]; rfl
  have hb0 : (cHeld0.envAt c.k g st.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) hreg0
  have hb13 : (cHeld0.envAt c.k g st.data).base 13 = g 45 := Env.base_eq (n := 584) hreg13
  obtain ⟨hS, hsd, h936⟩ := hA.p
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id hS
  obtain ⟨_, _, _, _, _, _, -, hlen, hgj, -, -, -, -, -, -, -, -, -, h240, -⟩ := hH.model
  have hj : j < segmentCount n c.threads := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hgj).1
  obtain ⟨_, -, -, hbs, -, -, h72⟩ := hH.bounds
  have hblt : bnd n c.threads j < 2 ^ 64 := wordAt8_lt (hbs (j + 1) (by omega))
  obtain ⟨nx, hn1, hn2, hnW⟩ := hH.nextAt h176
  refine At2.walkB hp hA wHeld0 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- the last segment
    have hc1 : (SBool.cmp .eq .W64 (.load 0 248 8) (.load 0 80 8)).eval
        (cHeld0.envAt c.k g st.data) = true := hc.1
    simp only [SBool.eval] at hc1
    rw [show (Sym.load 0 248 8).eval (cHeld0.envAt c.k g st.data) = BitVec.ofNat 64 (j + 1) from
        frame_load hb0 (o := 240) h240,
      show (Sym.load 0 80 8).eval (cHeld0.envAt c.k g st.data) =
        BitVec.ofNat 64 (segmentCount n c.threads) from frame_load hb0 (o := 72) h72,
      eq64 (wordAt8_lt h240) (wordAt8_lt h72)] at hc1
    exact absurd (by simpa using hc1) hne
  have hm : Match (cHeld0.envAt c.k g st.data) wHeld0.S1 st1.data := hm
  set E := cHeld0.envAt c.k g st.data with hE
  obtain ⟨hrspS, hrdiS, hrsiS, hrdxS⟩ := wHeld0_callRegs
  -- the leaf's writes: the return address, `held`'s ends
  have hsoL := hm.sameOutside_within hA.wf wHeld0_withinC
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hfr1 : ∀ u, u < 2448 → (u < 36 ∨ 40 ≤ u) → (u < 160 ∨ 168 ≤ u) →
      st1.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) :=
    fun u hu h3 h4 ↦ hsoL _ (by
      rw [← frame_add c u]
      by_cases a1 : u < 36
      · exact not_inLim hA.wf hreg0 (lo := 8) (hi := 44) (by decide) (by decide) (by omega) (by omega)
      by_cases a2 : u < 160
      · exact not_inLim hA.wf hreg0 (lo := 48) (hi := 168) (by decide) (by decide) (by omega)
          (by omega)
      · exact not_inLim hA.wf hreg0 (lo := 176) (hi := 2456) (by decide) (by decide) (by omega)
          (by omega))
  have hS1 : SeedsP c s t yp p n j es' bl own tb lines g st1.data :=
    hS.keep hL hm.df hk1 hsoL (fun q hq ↦ frameLim_scratch hH.sofar
      (show E.regions[0]? = _ from hreg0) (by decide) hq) fun u hu _ h3 h4 ↦ hfr1 u hu h3 h4
  obtain ⟨h50, hdf1, hok, h176a, σ, ab, hH1, hAE1, hlo, hEW, hoff⟩ := hS1
  have hso1 := hH1.sofar
  have h936a : WordAt st1.data.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat :=
    WordAt.of_agree h936 fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr1 _ (by omega) (by omega) (by omega)
  have hstore : ∀ {o r v : Nat}, (∀ i < 4, findWrite 0 (o + 8 + i) wHeld0.S1.mem =
      some (.load 13 r 4, i)) → o + 12 ≤ 2456 → WordAt st.data.dmem (g 45 + BitVec.ofNat 64 r) 4 v →
      WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 4 v := fun {o r v} hf ho hv ↦ by
    have ev : (Sym.load 13 r 4).eval E = BitVec.ofNat 64 v := load_of hb13 hv
    have hv32 := wordAt4_lt hv
    have ev' : ((Sym.load 13 r 4).eval E).toNat = v := by
      rw [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h := HeapBase.wordAt4_of_byteOf (x := (Sym.load 13 r 4).eval E) (by rw [ev']; exact hv32)
      (hm.bytesAt_write (v := .load 13 r 4) (show E.regions[0]? = _ from hreg0) (o := o + 8)
        (n := 4) (by omega) hf)
    rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o from frame_add c o,
      ev'] at h
    exact h
  have h160 : WordAt st1.data.dmem (c.R + 160#64) 4 nx.1 :=
    hstore (o := 160) (r := 528) wHeld0_storeC.2 (by decide) hn1
  have h36 : WordAt st1.data.dmem (c.R + 36#64) 4 nx.2 :=
    hstore (o := 36) (r := 532) wHeld0_storeC.1 (by decide) hn2
  -- the call's registers
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = c.R + 1024#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdiS]
    show E.base 0 + BitVec.ofInt 64 1032 = _
    rw [hb0]
    exact frame_add c 1024
  have hrsi1 : reg st1.data .rsi = c.R + 328#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsiS]
    show E.base 0 + BitVec.ofInt 64 336 = _
    rw [hb0]
    exact frame_add c 328
  have hrdx1 : (reg st1.data .rdx).toNat = bnd n c.threads j := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdxS]
    show (g 50).toNat = _
    rw [h50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblt]
  have hF : c.S + WalkMem.walkFrame - argsFrame + argsFrame = c.S + WalkMem.walkFrame :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : argsFrame ≤ WalkMem.walkFrame)
      (Nat.le_add_left _ _))
  obtain ⟨hc, hd, ha, hpre⟩ := hH1.argsPre hL hj hF hdf1 hrsp1 hrdi1 hrsi1 hrdx1
  -- the template's regions: data memory, neither the runtime's nor on the callee's stack
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (N : Nat), E.regions[r]? = some (b, N) →
      ∀ i < N, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b N hr i hi ↦ hk1 _ (hA.wf.mapped r b N hr i hi)
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have happ : ∀ (r : Nat) (b : BitVec 64) (N : Nat), E.regions[r]? = some (b, N) → ∀ i < N,
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨
        scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i)) := by
    intro r b N hr i hi h
    have hr' : (Top.baseRegions c ++ [(g 45, 584)])[r]? = some (b, N) := by rw [← hR0]; exact hr
    by_cases hwi : r ∈ wIdx
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r hwi)] at hr'
      exact not_out_of_wIdx hwi hr' hi (h.elim (hso1.out_of_own ·)
        (hso1.out_of_calleeScratch hL hrsp1 ·))
    · obtain ⟨h1, h2⟩ := cSteps_ro hL hso1 hH1.env.1 hg (hH1.out_live h176a) r b N
        (by rw [hRS]; exact hr') hwi i hi
      exact h.elim h1 fun h ↦ h2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
  have hGl : ∀ a, InRange (c.R + 1024#64) 32 a → InLim E [(0, 1032, 1064)] a := fun a h ↦ by
    obtain ⟨-, hR8, hRn, h1, h2⟩ := hso1.toNats
    unfold NoWrap at h2
    have e : (c.R + 1024#64).toNat = c.R.toNat + 1024 := by
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    have hfn := segRunFrame_eq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by dsimp only; omega, by dsimp only; omega⟩
  refine (At2.callS (Stp := AllocAbort) (B := cArgsRet) (H' := NoH)
    (P' := MapP c s t yp p n j es' bl own tb lines) hA hm hpc (hargs σ p hc hd ha) hpre rfl
    (σ := []) (res := []) (resM := [(0, 1032, 67), (0, 1040, 68), (0, 1056, 69)]) (p := 14)
    (lim := Serial.writable) (clim := [(0, 1032, 1064)]) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨
      (st1.data.dmem.get? a).isNone) wHeld0_edges.2 fun st2 hpost ↦ ?_).bind fun st2 h ↦
      h.elim (fun h ↦ kM _ st2 (baseG_of_low hg fun i hi ↦
        gMap_keep (by omega) (by omega) (by omega)) h) fun h ↦ .done _ (hR st2 h)
  obtain ⟨σ', mb, ctrl, T, hH2, hdf2, hstep, hrt, hfr2, hseed, hmb, hmbN⟩ :=
    hH1.argsPost hL hF hrsp1 hrdi1 hrdx1 hpost
  set g' := gC [] [] [(0, 1032, 67), (0, 1040, 68), (0, 1056, 69)] E st2.data
  have hgl : ∀ i, i ≠ 67 → i ≠ 68 → i ≠ 69 → g' i = g i := fun i h1 h2 h3 ↦ gMap_keep h1 h2 h3
  have hg' : BaseG c it g' := baseG_of_low hg fun i hi ↦ hgl i (by omega) (by omega) (by omega)
  have h45 : g' 45 = g 45 := hgl 45 (by decide) (by decide) (by decide)
  have hRr : cArgsRet.regions g' = Top.baseRegions c ++ [(g' 45, 584)] :=
    hg'.regions 2543 [] argW [outR] [outAl] [] [] [] 0 [] [] []
  have hb0' : (cArgsRet.envAt c.k g' st2.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cArgsRet.regions g')[0]? = _ by rw [hRr]; rfl)
  have hb13' : (cArgsRet.envAt c.k g' st2.data).base 13 = g 45 := by
    rw [← h45]
    exact Env.base_eq (n := 584) (show (cArgsRet.regions g')[13]? = _ by rw [hRr]; rfl)
  -- a word of the frame off the map's
  have fw : ∀ {o k v : Nat}, WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 1024 →
      WordAt st2.data.dmem (c.R + BitVec.ofNat 64 o) k v := fun h ho ↦
    WordAt.of_agree h fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr2 _ (by omega) (by omega)
  have h176b : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat := fw (o := 176) h176a (by decide)
  -- the map's words
  have hmw : ∀ (o : Nat) (v : Nat) (x : BitVec 64),
      x = word st2.data.dmem (E.base 0 + BitVec.ofNat 64 (1024 + o + 8)) →
      WordAt st2.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 o) 8 v → x = BitVec.ofNat 64 v :=
    fun o v x hx hv ↦ by
      rw [hx, hb0, frame_add c (1024 + o), BitVec.ofNat_add, ← BitVec.add_assoc]
      exact ProverAsm.Runtime.word_of_wordAt hv
  have g67 : g' 67 = ctrl := by
    rw [hmw 0 ctrl.toNat (g' 67) rfl (by simpa using hseed.1.ptr)]
    simp
  refine ⟨CallEff.of_rt_in hrt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) hGl hmapped happ,
    (fun q hq ↦ by cases hq), fresh2_none (by decide), fun q hq ↦ ?_, fun q hq ↦ ?_, fun a h ↦ ?_,
    (hgl 50 (by decide) (by decide) (by decide)).trans h50, hdf2, hok, hsd, by rw [h45]; exact h176b,
    by rw [h45]; exact fw (o := 936) h936a (by decide),
    hnW hne _ (fw (o := 160) h160 (by decide)) (fw (o := 36) h36 (by decide))
      ⟨fw (o := 684) hEW.1 (by decide), fw (o := 944) hEW.2 (by decide)⟩,
    σ', ab, mb, ctrl, T, hH2, hAE1.agree (fun i hi ↦ ?_) (fun x ⟨r, hr, hin⟩ ↦ ?_), hlo,
    fun b hb ↦ ?_, hseed, hmb, g67, hmw 8 _ _ rfl hseed.1.mask, hmw 24 _ _ rfl hseed.1.items⟩
  · -- the alias: output `j` at the frame's word `176`
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (cArgsRet.envAt c.k g' st2.data).load 0 (176 + 8) 8 =
      (cArgsRet.envAt c.k g' st2.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0' h176b, hb13', ProverX64V3Clmul.Trace.ofNat_toNat',
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL (show (cArgsRet.regions g')[0]? = _ by rw [hRr]; rfl)
      (show (cArgsRet.regions g')[10]? = _ by rw [hRr]; rfl)
      (show (cArgsRet.regions g')[11]? = _ by rw [hRr]; rfl) q hq'
  · -- the frame
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wHeld0_covC
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr2 _ (by omega) (by omega)
  · exact hstep.safe x (hso1.live_safe (hso1.live_of_lv (List.mem_append_left _ hr)) hin)
  · exact (List.mem_append.mp hb).elim (hoff b) fun h ↦ (hmbN b h).2.2

end

#guard_axioms held0_args

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
