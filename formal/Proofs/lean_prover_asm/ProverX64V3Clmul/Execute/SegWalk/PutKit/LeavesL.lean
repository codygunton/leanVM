module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): leaves whose cell is a `u32`'s low bits

As `over_leaf`, `push_leaf` and `spread_leaf` (`PutKit.Leaves`), for a copy that reads the cell
`t` from a 4-byte frame slot as 8 bytes: the cell's symbol `e` (`over`'s and `spread`'s ESI, the
event's `u32`) is any value whose low 32 bits are `t`.

- `over_leafL`: `Segment::over`, ESI's low 32 bits `t`;
- `push_leafL`: the event `Put(t, v)`, its cell's `u32` any value of low bits `t`;
- `spread_leafL`: `Segment::spread`, ESI's low 32 bits `t`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word state_eval stateReg_eval inLim_range
  lane_eval eq64_eval word_eq_iff same_of_nil at2_nextO mapped_sub noWrap_sub apart_sub inRange_add
  inRange_sub linked_eval limCall climSeg limAb below_eval atLeast_eval inRange_eval u32v)
open ProverX64V3Clmul.Execute.SegWalk.Arith (slot_own slot_over_eq)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-- **Through `Segment::over`**, as `over_leaf`, ESI any value `e` whose low 32 bits are the cell
`t`. -/
theorem over_leafL {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [(22, 32)] os) (hBa : B.aliases = [])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) (hbr : SegMem.SameRanges X.d.s b) (hown : X.d.s.own X.t = false)
    {S : SState} {a34 : Sym}
    (hok : callOk2 [(34, a34)] [(.rax, 22)] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all
      (covered [(34, a34)] (exOf [(.rax, 22)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {e : Sym} (hrsi : S.reg .rsi = some e)
    (he : ((e.eval (A.envAt k g st.data)).setWidth 32).toNat = X.t)
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PCb X fr b) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.d.R := SA.rsp_at hA hg
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi]
    exact he
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.d.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
  obtain ⟨σ2, h2, tb2, he0, hPc, hpost⟩ :=
    stepped_call hF hI (Q := fun h ↦ h = h0) H.toHFrame H.frIn ⟨σ0, h0, tb0, hs0, rfl⟩ hr0 hA.kept hdf hbo hr1 (hm.df.trans hdf) hk1 hw1
      fun p h ↦ ⟨slot_frame H.toHFrame h, .inr (.inl h)⟩
  have hownb : b.own X.t = false := by unfold SegMem.own; rw [hbo]; exact hown
  have e : b.slot X.t = b.over X.t := slot_over_eq (s := b) hownb
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · simp at hb
  have hS := hO σ2 h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
  unfold RunCfg.SpecStop at hS
  have hPc' : SegCallPre X.d.rt X.d.S σ2 (reg st1.data .rdi) h2 b X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 st1.data := by rw [hrdi1]; exact hPc
  have hin : SegIn E X.d.S (reg st1.data .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh st1.data := by
    rw [hrdi1, he0]
    exact hI.segIn hr1 hbo hbr.reads hs0.g hs0.empty
  refine (At2.callSR hA (Stp := E.Stp) (B := B) (σ := [(34, a34)]) (res := [(.rax, 22)]) (resM := [])
    (p := 2) (cp := []) (H' := NoH) (P' := PCb X fr b) (lim := limCall) (clim := climSeg)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) X.d)
    (Pc := fun m ↦ SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n
      X.d.gh tb2 m ∧ SegIn E X.d.S (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m)
    (Qc := fun m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 (b.over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (b.over (u32Arg m .rsi)).1) m m')
    hm hpc hS ⟨hPc', hin⟩ rfl hok ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  intro st2 hq
  have hq' : SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
      (b.over X.t).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = X.t ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (b.over X.t).1) st1.data st2.data := by
    have := hq
    simp only [hrsi1, hrdi1] at this
    exact this
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, i, hi, hfull, hkey, hrax, hcell⟩, hchg⟩ := hpost hq'
  have hg2 : Gh X (gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data) :=
    hg.overC H.ex (lookup_none (ks := [34]) rfl (by decide))
      (fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        intro h; rcases (show (22 : Nat) ∈ keptGh ∨ 50 ≤ 22 from h) with h | h
        · simp [keptGh] at h
        · omega)
  have g22 : gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data 22 =
      reg st2.data .rax := rfl
  obtain ⟨b, hb, o, ho32, hbo⟩ := hs3.held.overCell_at hi hfull
  have hnwb : NoWrap b.1 b.2 := hs3.held.disj.1 _ (mem_segRegions hb)
  have hcellA : reg st2.data .rax = b.1 + BitVec.ofNat 64 o := hrax.trans hbo
  have hF3 := (FrameOk.of_step H.on H.frame H.lookupsOff hs3).1
  have hfr : Fresh2 X.d.m0 st2.data (Out X.d) B
      (gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data) 2 := by
    refine fresh3 (B := B) (j := 22) (n := 32) SB.rs hg2 ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [g22, hcellA]
    · exact mapped_sub (hs3.held.live b hb).2.1 ho32
    · exact noWrap_sub hnwb ho32 (by decide)
    · exact apart_sub hnwb ho32 (by decide) (apart_symm (hF3.seg b (mem_segRegions hb)))
    · exact apart_sub hnwb ho32 (by decide)
        (apart_symm ((List.pairwise_cons.1 hs3.held.disj.2).1 b (by simp [hb])))
    · intro _ j hj
      exact (blocks_out hs3 ⟨b, hb, inRange_sub hnwb ho32 (inRange_add hj)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) climSeg a ∨ Out X.d a ∨ Unm X.d.m0 a := fun a hne ↦ by
    rcases hchg a hne with h | h | h
    · have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
      exact .inl (FrameAddress.inLim_of (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
        (by unfold segBytes at h2; omega))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨⟨FrameAddress.rc_frame (c := X.d) hA hAb hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by rw [hBa] at hq; cases hq),
    SB.bd H hg2,
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.elim id False.elim)),
    hg2, hdf2, σ3, h3, tb3, ?_, ?_⟩
  · rw [e]
    exact hs3
  · refine ⟨?_, .inr ⟨hown, i, hi, hfull, hkey, hrax⟩, ?_⟩
    · rw [e]
      exact hcell
    · unfold Flag
      simp only [hown, Bool.false_eq_true, ↓reduceIte]
      exact hfl

/-- **The event pushed**, as `push_leaf`, the event's cell any value `e` whose low 32 bits are
`t`. -/
theorem push_leafL (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(23, 32)] os)
    (hAb : A.born = [2]) (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PV X fr) g st) {S : SState}
    {l0 l1 l2 : Sym} (hok : edgeOk2 [] A B 2 S [(1, 16, 24), (2, 0, 32)] = true)
    (hcov : (A.dirty ++ [(1, 16, 24)]).all (covered [] [] A B) = true)
    (p0 : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i))
    (p1 : ∀ i < 4, findWrite 2 (0 + i) S.mem = some (.lit 0, i))
    {e : Sym} (p2 : ∀ i < 4, findWrite 2 (4 + i) S.mem = some (e, i))
    (he : (e.eval (A.envAt k g st.data)).toNat % 2 ^ 32 = X.t)
    (p3 : ∀ i < 8, findWrite 2 (8 + i) S.mem = some (l0, i))
    (p4 : ∀ i < 8, findWrite 2 (16 + i) S.mem = some (l1, i))
    (p5 : ∀ i < 8, findWrite 2 (24 + i) S.mem = some (l2, i))
    (hl0 : LaneSym X X.v.c0.lane l0) (hl1 : LaneSym X X.v.c1.lane l1)
    (hl2 : LaneSym X X.v.c2.lane l2)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PL X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt, h39, h23⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := [(23, 32)]) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) :=
    fun p hp ↦ hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦ hp (by
      obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (inLim_range hb1 hnwS (by decide)
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩)
      · refine .inr ?_
        rw [← h23]
        have := inLim_range (r := 2) (lo := 0) (hi := 32) hb2 hnw23 le_rfl
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have hlen : WordAt st'.data.dmem (X.d.sa + 16#64) 8 ((s2 X).seg.events.size + 1) := by
    refine wordAt_of_write hm hb1 (o := 16) (n := 8) (by decide) p0 ?_
    show (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 1)).toNat % 2 ^ 64 = _
    have hl : (s2 X).seg.events.size + 1 < 2 ^ 64 := by unfold NoWrap at hnwB; omega
    rw [h38, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hl]
  have he : EventAt st'.data.dmem
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) (.put X.t X.v) := by
    rw [← h23]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 4) (by decide) p1 (x := 0) rfl
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · refine wordAt_of_write hm hb2 (o := 4) (n := 4) (by decide) p2 ?_
      exact he
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) p3 (hl0 (A.envAt k g st.data) hg)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) p4
        (hl1 (A.envAt k g st.data) hg)
    · exact wordAt_of_write hm hb2 (o := 24) (n := 8) (by decide) p5
        (hl2 (A.envAt k g st.data) hg)
  have hs3 : s3 X = (s2 X).event (.put X.t X.v) := by
    unfold s3; rw [hown]; rfl
  have hY : ∀ p, (InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh (s2 X).mem.g,
        InRange r.1 r.2 p ∧ (InRange X.d.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (A.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    refine stepped_write' H.toHFrame (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (SA.rsp_at hA hg) hk hwY ?_ rfl s2_seg_own
      (fun p hp ↦ by
        obtain ⟨r, hr, hin, -⟩ := hY p hp; exact hs.held.isSome_of_regions ⟨r, hr, hin⟩)
    intro σ3 h3 tb3 hs3' e
    subst e
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, h3, rfl, fun _ h ↦ h,
      hs3'.held.event hk hlt (fun p _ h1 h2' ↦ hwY p fun h ↦ h.elim h1 h2') hlen he, hw, h48⟩
    · obtain ⟨-, -, -, h⟩ := hY p hp
      exact h.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · obtain ⟨r, hr, hin, -⟩ := hY p hp
      exact hs3'.held.notOwned p ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hin, -⟩ := hY _ hp
      exact hs3'.held.got r hr l hl i hi hin
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  refine ⟨_, at2_nextO (B := B) (P' := PL X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg') ?_
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  rintro a (ha | ha)
  · obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := ha
    have hq' : q ∈ A.dirty ++ [(1, 16, 24)] ∨ q = (2, 0, 32) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
    rcases hq' with hq' | rfl
    · exact .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        ⟨q, hq', b, sz, hb, h1, h2'⟩)
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (born_out hA (r := 2) (by rw [hAb]; exact List.mem_singleton_self 2) hb2
        (by omega) h2'))
  · exact ha.elim

/-- **A linked cell: `Segment::spread`**, as `spread_leaf`, ESI any value `e` whose low 32 bits
are the cell `t`. -/
theorem spread_leafL {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [] os) (hBa : B.aliases = [])
    {vo : Nat} (hvo : vo + 24 ≤ 2800) (hval : ∀ w ∈ valAt vo, w ∈ A.words)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PL X fr) g st) (hlk : (cx X).state = .linked)
    {S : SState} (hok : callOk2 [] [] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered [] [] A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {e : Sym} (hrsi : S.reg .rsi = some e)
    (he : ((e.eval (A.envAt k g st.data)).setWidth 32).toNat = X.t)
    (hrdx : S.reg .rdx = some (.ptr 0 ((vo : Int) + 8)))
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call spreadLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PX X fr) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, σ0, h0, tb0, hs0, hw, -⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi]
    exact he
  have hrdx1 : reg st1.data .rdx = X.d.R + BitVec.ofNat 64 vo := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ hrdx]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((vo : Int) + 8) = _
    rw [hb0, show ((vo : Int) + 8) = ((vo + 8 : Nat) : Int) by omega, BitVec.ofInt_natCast,
      FrameAddress.sub8_add _ (vo + 8) (by omega), Nat.add_sub_cancel]
  have hfs := FrameAddress.frame_sub H.toHFrame (j := vo + 8) (n := 24) (by omega)
    (by simp only [frameRegBytes]; omega) (by decide)
  rw [Nat.add_sub_cancel] at hfs
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hval1 : WordE st1.data.dmem (X.d.R + BitVec.ofNat 64 vo) X.v := by
    have hv0 := val_word (B := A) (rest := []) SA.rs hval hA hg
    have hag : ∀ o < 24, st1.data.dmem.get? (X.d.R + BitVec.ofNat 64 vo + BitVec.ofNat 64 o) =
        st.data.dmem.get? (X.d.R + BitVec.ofNat 64 vo + BitVec.ofNat 64 o) := fun o ho ↦ by
      refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have e : (X.d.R + BitVec.ofNat 64 vo).toNat = X.d.R.toNat - 8 + (vo + 8) := hfs.2.1
      have hnw : (X.d.R + BitVec.ofNat 64 vo).toNat + 24 ≤ 2 ^ 64 := hfs.1
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e] at h2
      omega
    exact ⟨WordAt.of_agree hv0.1 fun i hi ↦ hag i (by omega),
      WordAt.of_agree hv0.2.1 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (8 + i) (by omega),
      WordAt.of_agree hv0.2.2 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (16 + i) (by omega)⟩
  have hput : X.d.s.put X.t X.v = (s3 X).spread X.t X.v := by rw [put_s3 hw]; simp [hlk]
  have hg' : Gh X (gC [] [] [] (A.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := []) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hS := fun σ2 h2 tb2 ↦ hSp σ2 h2 (s3 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 X.v
  refine (seg_call hF hI (B := B) (rest := []) H.toHFrame H.frIn (by rw [SA.rs, List.append_nil]) hAb
    SB.rs hBa H.osOk SB.bounds hA hg hdf (Q := fun h ↦ h = h0) ⟨σ0, h0, tb0, hs0, rfl⟩
    (SA.rsp_at hA hg) s3_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 m ∧ SpreadArgs σ2 m X.d.S (reg m .rdi) X.d.ga X.d.pgt X.d.n X.d.pg h2
        (s3 X) X.d.gh tb2 X.v) ∧ SegIn E X.d.S (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m ∧
        Reads E (InRange (reg m .rdx) 24) ∧ Room E (s3 X) 1 1)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 ((s3 X).spread (u32Arg m .rsi) X.v) (fun _ ↦ False)
      (fun _ _ ↦ True) m m')
    (P' := PX X fr) (fun σ2 h2 tb2 m hm' ↦ hS σ2 h2 tb2 m hm') ?_ ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · rintro σ2 h2 tb2 rfl hFr hpre hr1
    refine ⟨⟨by rw [hrdi1]; exact hpre, by
      rw [hrdi1]
      exact .of_frame (j := vo + 8) hFr hpre hr1 (by omega) (by omega)
        (by rw [hrdx1, FrameAddress.sub8_add _ (vo + 8) (by omega), Nat.add_sub_cancel])
        (by rw [hrdx1]; exact hval1) (ownPaged_of_own H.toHFrame.ownPaged s3_seg_own)⟩,
      by rw [hrdi1]; exact hI.segIn hr1 s3_seg_own s3_ranges.reads hs0.g hs0.empty, fun d q hq ↦ ?_, s3_room H hI.room hw⟩
    rw [hrdx1] at hq
    exact (hR.stk d q (hI.frame q (hfs.2.2 q hq))).1
  · rintro σ2 h2 tb2 d2 rfl hq
    refine ⟨(s3 X).spread X.t X.v, fun _ _ ↦ True, ?_, fun σ3 h3 tb3 hs3 _ hdf2 ↦
      ⟨hg', SB.fresh, hg', hdf2, σ3, h3, tb3, by rw [hput]; exact hs3, trivial⟩⟩
    have := hq
    simp only [hrdi1, hrsi1] at this
    exact this

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
