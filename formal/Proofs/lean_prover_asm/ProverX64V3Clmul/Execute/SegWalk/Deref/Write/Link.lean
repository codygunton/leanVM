module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.LinkWalks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Tails
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowPut
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `link`'s tail

`link_tail`: `LinkTailSpec` (`Write/Tails.lean`) by `Segment::link`'s contract (`LinkSpec`). The
tail runs as a `PutKit` piece (`linkX`): its context the handler's at the tail's entry (`Mid`'s
step's witnesses), the cell `a2`, no word, its own ghosts `a3` (`56`) and `a2`'s 8 bytes (`63`),
over the cuts of `Write.LinkCuts`:

- `lk_at`: the entry is at `lkEnt`;
- `lk_call`: the call of `link(a2, a3)` (`PutKit.seg_call`), to `lkRet` with the machine linked;
- `lk_keep`: the walk after the call, which writes nothing, to `lkExit`;
- `link_tail`: `Mid` after the call (`Deref.Mid.of_step`, `keeps_link`) and the bumps' words and
  registers from the exit cut, as `pow_tail`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre gE ExOk Shape)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **`link`'s piece**: the handler's context `c` at the tail's entry `m` (the machine `s`, the
runtime `σ'`, the tables `h'`, `TABLE` `tb'` of `Mid`'s step), the cell `a2`, no word; the ghosts
`a3` (`56`) and `a2`'s 8 bytes (`63`). -/
def linkX (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) (a2 a3 v32 : Nat) : PCtx :=
  ⟨c.toHCtx.at σ' h' s tb' m, a2, 0, putEx a3 v32⟩

/-- At `link`'s cuts: the kit's facts, the machine stepped to `s'`. -/
def PLk [Kraken.Labels] (X : PCtx) (s' : SegMem GPow) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X [] s' fun _ ↦ True

end

public section

variable [Host] {E : RunCfg} {k : Nat} {X : PCtx} {a3 v32 : Nat}

omit [Host] in
theorem lk_exOk (hex : X.ex = putEx a3 v32) : ExOk X := fun p hp ↦ by
  rw [hex] at hp ⊢
  simp only [putEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
theorem lk_g56 (hex : X.ex = putEx a3 v32) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 56 = BitVec.ofNat 64 a3 :=
  hg.ex (56, BitVec.ofNat 64 a3) (by rw [hex]; simp [putEx])

omit [Host] in
theorem lk_g63 (hex : X.ex = putEx a3 v32) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 63 = BitVec.ofNat 64 v32 :=
  hg.ex (63, BitVec.ofNat 64 v32) (by rw [hex]; simp [putEx])

omit [Host] in
/-- R12's `a2`: the low 32 bits of `a2`'s 8 bytes. -/
theorem r12S_eval [Kraken.Labels] {env : Env} (h : env.vars 63 = BitVec.ofNat 64 v32) :
    (r12S.eval env).toNat = v32 % 2 ^ 32 := by
  show (UnOp.apply .trunc .W32 (env.vars 63)).toNat = _
  rw [h]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The tail's entry is at the cut `lkEnt`**: RDI the segment, R12 `a2`, the frame's words. -/
theorem lk_at (H : HFrame X.d) (hex : X.ex = putEx a3 v32)
    (hrdi : reg X.d.m0 .rdi = X.d.sa) (hr12 : (reg X.d.m0 .r12).toNat = v32 % 2 ^ 32)
    (segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat)
    (a2W : WordAt X.d.m0.dmem (X.d.R + 32#64) 8 v32)
    (a3W : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 a3)
    (a3W48 : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 a3) (hdf : X.d.m0.df = false) :
    At2 k X.d.m0 8 (Out X.d) NoH lkEnt (PLk X X.d.s) (gE X)
      ⟨X.d.m0, Host.addrOf (k + lkEnt.i)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H (lk_exOk hex)) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := by
    have hg : Gh X (gE X) := PutKit.gE_gh H (lk_exOk hex)
    obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := lkEnt) (rest := []) rfl (g := gE X)
      (d := X.d.m0)
    rw [hg.base] at b0
    rw [hg.sa] at b1
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · have hp' : p = (.rsp, .ptr 0 8) ∨ p = (.rdi, .ptr 1 0) ∨ p = (.r12, r12S) ∨
          p = (.r15, .var 15) := by
        simpa only [lkEnt, mkPut, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
          List.nil_append] using hp
      rcases hp' with rfl | rfl | rfl | rfl
      · show rspOf X.d.m0 = (lkEnt.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show X.d.m0.regs.get64 .rdi = (lkEnt.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hrdi
      · apply BitVec.eq_of_toNat_eq
        show (reg X.d.m0 .r12).toNat = (r12S.eval (lkEnt.envAt k (gE X) X.d.m0)).toNat
        rw [hr12, r12S_eval (env := lkEnt.envAt k (gE X) X.d.m0) (lk_g63 hex hg)]
      · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
    · simp only [lkEnt, mkPut, putWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      change X.d.m0.dmem.get? ((lkEnt.envAt k _ X.d.m0).base w'.r +
        BitVec.ofNat 64 (w'.off + i)) = some (Sym.byteOf (w'.v.eval (lkEnt.envAt k _ X.d.m0)) i)
      rcases hw with rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
      · rw [b0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact segW)) ?_ i hi
        show ((lkEnt.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW a2W)
          (by show (gE X 63).toNat = _; rw [lk_g63 hex hg]
              exact toNat_ofNat_of_wordAt a2W le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW a3W)
          (by show (gE X 56).toNat = _; rw [lk_g56 hex hg]
              exact toNat_ofNat_of_wordAt a3W le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW a3W48)
          (by show (gE X 56).toNat = _; rw [lk_g56 hex hg]
              exact toNat_ofNat_of_wordAt a3W48 le_rfl) i hi
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr' _ := by
    have hreg := PutKit.regions_rs (k := k) (B := lkEnt) (rest := []) rfl (g := gE X)
      (d := X.d.m0)
    have hg : Gh X (gE X) := PutKit.gE_gh H (lk_exOk hex)
    rw [hg.base, hg.sa] at hreg
    have hr'' : (lkEnt.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr'
    rw [hreg] at hr''
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr'').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr'' <;> obtain ⟨rfl, rfl⟩ := hr''
    · exact out_frame H
    · exact out_seg H
  born r hr' := by cases hr'
  p := ⟨PutKit.gE_gh H (lk_exOk hex), hdf, PutKit.stepped_refl H⟩

/-- **A walk that writes nothing**, from `A` to `B`, both over the frame and the segment alone:
the machine stepped to `s'` at `B` as at `A`. -/
theorem lk_keep (H : LPre X [] []) {A B : Cut2} (SA : Shape A [] []) (SB : Shape B [] [])
    (hBa : B.aliases = []) {s' : SegMem GPow} (ho : s'.seg.own = X.d.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PLk X s') g st)
    {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PLk X s') st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (PutKit.lookup_none (ks := []) rfl (by decide))
  have hstep : PutKit.Stepped X [] s' (fun _ ↦ True) st'.data :=
    PutKit.stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) ho fun _ h ↦ h
  exact ⟨_, hA.next (B := B) (P' := PLk X s') (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **`Segment::link(a2, a3)`**: a leaf from `lkEnt` at the call (RDI the segment, ESI `a2`'s 8
bytes, EDX `a3`), to `lkRet` with the machine linked, or a stop entry. -/
theorem lk_call (hF : E.Full) (hI : HIn E X.d) (hL : LinkE E X.d.rt X.d.S) (H : LPre X [] []) (hex : X.ex = putEx a3 v32)
    (hlow : v32 % 2 ^ 32 = X.t) (ha3 : a3 < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH lkEnt (PLk X X.d.s) g st) {lf : Leaf}
    (hlf : Lk.CallLeaf lf) {st1 : MachineState} (hm : Match (lkEnt.envAt k g st.data) lf.S st1.data)
    (hpc : lf.stop.Ok (lkEnt.envAt k g st.data) k st1) :
    Eventually E.tr
      (fun st' ↦ AtP k X lkRet (PLk X (X.d.s.link X.t a3)) st' ∨ E.Stp st') st1 := by
  obtain ⟨hs, hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := hlf
  rw [hs] at hpc
  obtain ⟨hg, hdf, σ0, h0, tb0, hs0, -⟩ := hA.p
  have SA : Shape lkEnt [] [] := ⟨rfl, rfl, rfl⟩
  have SB : Shape lkRet [] [] := ⟨rfl, rfl, rfl⟩
  have hreg := PutKit.regions_eq (k := k) (B := lkEnt) (rest := []) SA.rs hg (d := st.data)
  have hb1 : (lkEnt.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (lkEnt.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi]
    show ((g 63).setWidth 32).toNat = _
    rw [lk_g63 hex hg, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hrdx1 : u32Arg st1.data .rdx = a3 := by
    show ((st1.data.regs.get64 .rdx).setWidth 32).toNat = _
    rw [hm.regs .rdx _ hrdx]
    show ((g 56).setWidth 32).toNat = _
    rw [lk_g56 hex hg, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hg' : ∀ d2, Gh X (gC [] [] [] (lkEnt.envAt k g st.data) d2) := fun _ ↦
    hg.overC H.ex (PutKit.lookup_none (ks := []) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hS := fun σ2 h2 tb2 ↦ hL σ2 h2 X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
  refine (PutKit.seg_call hF hI (B := lkRet) (rest := []) H.toHFrame H.frIn rfl rfl SB.rs rfl H.osOk
    SB.bounds hA hg hdf (Q := fun h ↦ h = h0) ⟨σ0, h0, tb0, hs0, rfl⟩ (SA.rsp_at hA hg) rfl hm hpc
    rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 X.d.s X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 m ∧ SegIn E X.d.S (reg m .rdi) h2 X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m ∧ Room E X.d.s 1 1)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 X.d.s X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 (X.d.s.link (u32Arg m .rsi) (u32Arg m .rdx)) (fun _ ↦ False)
      (fun _ _ ↦ True) m m')
    (P' := PLk X (X.d.s.link X.t a3)) (fun σ2 h2 tb2 m hm' ↦ hS σ2 h2 tb2 m hm') ?_ ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · rintro σ2 h2 tb2 rfl - hpre hr
    rw [hrdi1]
    exact ⟨hpre, hI.segIn hr rfl rfl rfl hs0.empty, hI.room⟩
  · rintro σ2 h2 tb2 d2 rfl hq
    refine ⟨X.d.s.link X.t a3, fun _ _ ↦ True, ?_, fun σ3 h3 tb3 hs3 _ hdf2 ↦
      ⟨hg' d2, SB.fresh, hg' d2, hdf2, σ3, h3, tb3, hs3, trivial⟩⟩
    have := hq
    simp only [hrdi1, hrsi1, hrdx1] at this
    exact this

/-- **`link`'s tail**, by `Segment::link`'s contract: from 7194, the bumps' entry with
`s.link a2 a3`, or a stop entry. -/
theorem link_tail (hR : E.Ok) (hF : E.Full) (hp : Placed code k) {c : OpCtx} (hI : HIn E c.toHCtx) (hop : OpPre c) (hL : LinkE E c.rt c.S) :
    LinkTailSpec E k c := by
  intro a2 a3 v32 s m T hroom
  have M1 : Mid c s m := T.toMid
  obtain ⟨σ', h', tb', hst', hra', hOn', hF', hlk', hro'⟩ := M1.step
  let X : PCtx := linkX c σ' h' s tb' m a2 a3 v32
  have hex : X.ex = putEx a3 v32 := rfl
  have HX : HFrame X.d := ⟨M1.rsp, hOn', M1.align, hF', hlk', ownPaged_of_own M1.ownPaged M1.own⟩
  have ha2 : a2 < 2 ^ 28 := by have := T.a2Lt; unfold maxCells at this; exact this
  have ha3 : a3 < 2 ^ 28 := by have := T.a3Lt; unfold maxCells at this; exact this
  have hv32 : v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt T.a2W8; simpa using this
  have hlow : v32 % 2 ^ 32 = a2 := T.v32a
  have HL : LPre X [] [] :=
    { toHFrame := HX, ex := lk_exOk hex, tlt := ha2, frIn := PutKit.frIn_of HX (by decide),
      osOk := by decide }
  have hIX : HIn E X.d := M1.hin hop hI hst' hroom
  have hA0 : At2 k X.d.m0 8 (Out X.d) NoH lkEnt (PLk X X.d.s) (gE X)
      ⟨X.d.m0, Host.addrOf (k + lkEnt.i)⟩ :=
    lk_at HX hex T.rdi (T.r12.trans hlow.symm) M1.segW T.a2W8 T.a3W T.a3W48 M1.df
  obtain ⟨cs, lv, hw, hl⟩ := Lk.walkE
  refine At2.walkE hR hp hA0 (PutKit.cut_rs hR hIX rfl hA0.p.1.base hA0.p.1.sa _) hw
    (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; exact PutKit.retOk_of rfl)
    (allOf_of_forall fun lf hlf st1 ⟨hm, _, hpc⟩ ↦ ?_)
  refine (lk_call hF hIX (hL : LinkE E X.d.rt X.d.S) HL hex hlow (by omega) hA0 (hl lf hlf) hm
    hpc).bindR fun st2 h ↦ ?_
  rcases h with ⟨g2, hRt⟩ | h
  · obtain ⟨cs', lv', hw', hl'⟩ := Lk.walkR
    refine At2.walkE hR hp hRt (PutKit.cut_rs hR hIX rfl hRt.p.1.base hRt.p.1.sa _) hw' (allOf_of_forall fun lf hlf ↦ by rw [(hl' lf hlf).1]; trivial)
      (allOf_of_forall fun lf hlf st3 ⟨hm', _, hpc'⟩ ↦ ?_)
    obtain ⟨hs', hok', hcov'⟩ := hl' lf hlf
    rw [hs'] at hpc'
    have K := keeps_link s a2 a3
    obtain ⟨g', hE⟩ := lk_keep (k := k) HL ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl K.own hRt hok'
      hcov' hm' hpc'
    obtain ⟨hg', hdf', σ3, h3, tb3, hs3, -⟩ := hE.p
    obtain ⟨xr, x15, x12, x14, xw32, xw24, xw48, xd⟩ := exit_facts
    have hErs : lkExit.rs = PutKit.rs ++ [] := rfl
    have hrsp' : rspOf st3.data = c.R := PutKit.cut_rsp hErs xr hE hg'
    have hr15' : reg st3.data .r15 = reg m .r15 := by
      show st3.data.regs.get64 .r15 = _
      rw [hE.m.regs .r15 _ x15]
      exact hE.fixed.regs .r15
    have M2 : Mid c (s.link a2 a3) st3.data :=
      M1.of_step hst' hra' hOn' hF' hlk' hro' hs3
        (fun p hp ↦ wp_mid HX rfl rfl M1.entry.1 (by decide) hp)
        (fun p hp ↦ PutKit.WP_ro HX HL.frIn hp) K.own (SegMem.link_ranges _ _ _) (M1.cache.core (SegMem.link_core _ _ _)) K.rows (K.nbump.trans M1.nbump)
        (fun k' ↦ by rw [K.counts k']; exact M1.fit k') hrsp' hdf' hr15'
        (keep_at HX rfl hErs hE hg' xd)
    have h63 := lk_g63 hex hg'
    have hw32 := frame_wordP (X := X) (o := 32) hErs hE hg' xw32 (by
      show (g' 63).toNat = _; rw [h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]) (by
      simpa using hv32)
    have e12 : (reg st3.data .r12).toNat = a2 := by
      show (st3.data.regs.get64 .r12).toNat = _
      rw [hE.m.regs .r12 _ x12]
      show (UnOp.apply .trunc .W32 (g' 63)).toNat = _
      rw [h63]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have e14 : (reg st3.data .r14).toNat = a2 + 1 := by
      show (st3.data.regs.get64 .r14).toNat = _
      rw [hE.m.regs .r14 _ x14]
      show (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (g' 63)) (BitVec.ofNat 64 1)).toNat = _
      rw [h63]
      simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth,
        BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact .done _ (.inl ⟨hE.pc, {
      toMid := M2
      a2Lt := T.a2Lt
      a3Lt := T.a3Lt
      a2W := by have := wordAt4 hw32; rwa [hlow] at this
      a3W := frame_wordP (X := X) (o := 24) hErs hE hg' xw24 (x := a3) (by
        show (g' 56).toNat = _; rw [lk_g56 hex hg', BitVec.toNat_ofNat]; omega) (by omega)
      a3W48 := frame_wordP (X := X) (o := 48) hErs hE hg' xw48 (x := a3) (by
        show (g' 56).toNat = _; rw [lk_g56 hex hg', BitVec.toNat_ofNat]; omega) (by omega)
      r12 := e12
      r14 := e14 }⟩)
  · exact .done _ (.inr h)

end

#guard_axioms link_tail

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
