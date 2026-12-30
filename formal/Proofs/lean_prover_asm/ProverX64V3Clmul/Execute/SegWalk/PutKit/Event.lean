module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An event's push in `walk::<Segment>` (x86-64), generic in the machine and the event

A piece of the kit's convention (`PutKit.Setup`) that pushes an event `e` on the machine `b` (its
own ranges the entry's) with a fact `q` carried: the events' `Vec` with room (`EG`), the new
event's slot (`EV`), the event pushed (`b.event e`). The leaves are `GetKit`'s and `PutKit`'s
(`room_leaf`, `grow_leaf`, `evSlot_leaf`, `push_leaf`) for any `b` and `e`; `push_leafE` takes the
event's bytes (`EventAt`) from the caller.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word lane_eval eq64_eval same_of_nil
  at2_nextO mapped_sub noWrap_sub apart_sub inRange_add inRange_sub limCall climSeg limAb
  inLim_range)
open ProverAsm.Model.Segments (SegMem Event)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

@[expose] public section

/-- **The events' `Vec` with room**: its length (ghost 38) below the capacity. -/
def EG [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (b : SegMem GPow) (q : Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  PF X fr b (fun h2 ↦ q ∧ g 38 = BitVec.ofNat 64 b.seg.events.size ∧
    b.seg.events.size < h2.x.events.cap.toNat) g m

/-- **The new event's slot**: as `EG`, the events' pointer (ghost 39), the event's place (ghost
23). -/
def EV [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (b : SegMem GPow) (q : Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  PF X fr b (fun h2 ↦ q ∧ g 38 = BitVec.ofNat 64 b.seg.events.size ∧
    b.seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr ∧
    g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size)) g m

end

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}
  {b : SegMem GPow} (hbo : b.seg.own = X.d.s.seg.own) {q : Prop} {e : Event}
include hbo

/-- **Room for the event**, a leaf from `A` (an event to push) at `B`, the length (`.load 1 16 8`)
its new ghost 38. -/
theorem room_leafE (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ q) g st)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : edgeOk2 [(38, a38)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(38, a38)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data))
      ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = false)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (EG X fr b q) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hev⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨ecap, -, elen, hle⟩ := ev_words hs.held hb1 rfl
  have hlt : b.seg.events.size < h2.x.events.cap.toNat := by
    rw [elen, ecap, eq64_eval, decide_eq_false_iff_not] at hroom
    exact Nat.lt_of_le_of_ne hle fun he ↦ hroom (by rw [he])
  have hg' : Gh X (gOf [(38, a38)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [38]) rfl (by decide))
  have h38' : gOf [(38, a38)] (A.envAt k g st.data) 38 =
      BitVec.ofNat 64 b.seg.events.size := by
    show a38.eval _ = _
    rw [h38, elen]
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      q ∧ gOf [(38, a38)] (A.envAt k g st.data) 38 =
        BitVec.ofNat 64 b.seg.events.size ∧
      b.seg.events.size < h.x.events.cap.toNat) ⟨σ2, h2, tb2, hs, rfl⟩
    (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) hbo
    fun _ e ↦ by subst e; exact ⟨hev, h38', hlt⟩
  exact ⟨_, hA.next (B := B) (P' := EG X fr b q) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(38, a38)]) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The events' `Vec` full: `grow_one<Event>`**, a leaf from `A` (an event to push) at the call
(RDI the events' `Vec`), the length its new ghost 38; at `B` after the call, or a stop entry. `hroom`: the lists of `b` have room; `hfull`: the
leaf's test. -/
theorem grow_leafE {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hroom : Room E b 1 1) (hG : GrowOneE E
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S) (H : LPre X fr os)
    {A B : Cut2} (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ q) g st)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : callOk2 [(38, a38)] [] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered [(38, a38)] [] A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hfull : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data)) ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (EG X fr b q) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ0, h0, tb0, hs0, hev⟩ := hst
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    rfl
  have hfit := hroom.eventsFit (n := 0) rfl (ev_full hs0.held hb1 rfl hfull)
  have hS := growVec_seg .events hG
  have hg' : Gh X (gC [(38, a38)] [] [] (A.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := [38]) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  refine (seg_call hF hI (B := B) (rest := []) H.toHFrame H.frIn (by rw [SA.rs, List.append_nil]) hAb
    SB.rs hBa H.osOk SB.bounds hA hg hdf
    (Q := fun h ↦ h = h0 ∧ _) ⟨σ0, h0, tb0, hs0, rfl, hev⟩ (SA.rsp_at hA hg)
    hbo hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 b X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 m ∧ reg m .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off) ∧ GrowIn E σ2 X.d.S SegVec.events.size (SegVec.events.hdr h2.x) m)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 b X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 b (fun _ ↦ False)
      (fun h' _ ↦ GrownVec .events h2 b.seg h') m m')
    (P' := EG X fr b q)
    (fun σ2 h2 tb2 m hm' ↦ hS σ2 X.d.sa h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m hm')
    (fun σ2 h2 tb2 hq _ hpre hr ↦ ⟨⟨hpre, hrdi1⟩, hI.growIn hnwS hr .events hrdi1 hpre.toSegOn hs0.g (hq.1 ▸ hfit)⟩) ?_).monoR fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro σ2 h2 tb2 d2 ⟨rfl, -⟩ hq
  refine ⟨b, _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg', SB.fresh, hg', hdf2,
    σ3, h3, tb3, hs3, ?_⟩⟩
  obtain ⟨y, rfl, -, hlty⟩ := hret
  obtain ⟨-, -, elen, -⟩ := ev_words hs0.held hb1 rfl
  refine ⟨hev, ?_, hlty⟩
  show a38.eval _ = _
  rw [h38, elen]

/-- **The event's place**: a leaf from `A` (the events' `Vec` with room) at `B` (region 2 the new
event's 32 bytes in the events' block, ghost 23, born), the events' pointer (`.load 1 8 8`) its
new ghost 39. -/
theorem evSlot_leafE (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os)
    (SB : Shape B [(23, 32)] os)
    (hBa : B.aliases = [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (EG X fr b q) g st) {S : SState} {a39 aof : Sym}
    (ha39 : a39 = .load 1 8 8) (haof : aof = .bin .shl .W64 (.var 38) (.lit 5))
    (hok : edgeOk2 [(23, mkAdd64 a39 aof), (39, a39)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(23, mkAdd64 a39 aof), (39, a39)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (EV X fr b q) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hev, h38, hlt⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨-, eptr, -, -⟩ := ev_words hs.held hb1 rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hoff : 32 * b.seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hsz : 32 * b.seg.events.size < 2 ^ 64 := by
    unfold NoWrap at hnwB; omega
  have hshl : BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * b.seg.events.size) := by
    rw [h38]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
      shiftCount, shiftMask]
    rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 from rfl,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt hsz, Nat.shiftLeft_eq]
    omega
  have h39 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 =
      h2.x.events.ptr := by
    show a39.eval _ = _
    rw [ha39, eptr]
  have h23 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
      h2.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size) := by
    show (mkAdd64 a39 aof).eval _ = _
    rw [eval_mkAdd64, ha39, haof, eptr]
    show _ + BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) = _
    rw [hshl]
  have hg' : Gh X (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [23, 39]) rfl (by decide))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B
      (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := 23) (n := 32) SB.rs hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [h23]
    · exact fun i hi ↦ hk _ (mapped_sub (hs.held.live _ hblk).2.1 hoff i hi)
    · exact noWrap_sub hnwB hoff (by decide)
    · exact apart_sub hnwB hoff (by decide) (apart_symm (hF.seg _ (mem_segRegions hblk)))
    · exact apart_sub hnwB hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 hs.held.disj.2).1
          (h2.x.events.ptr, 32 * h2.x.events.cap.toNat) (by simp [hblk])))
    · intro _ i hi
      exact (blocks_out hs ⟨_, hblk, inRange_sub hnwB hoff (inRange_add hi)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      q ∧ gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 =
        BitVec.ofNat 64 b.seg.events.size ∧
      b.seg.events.size < h.x.events.cap.toNat ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 = h.x.events.ptr ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
        h.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size))
    ⟨σ2, h2, tb2, hs, rfl⟩ (SA.rsp_at hA hg) hk
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) hbo
    fun _ e ↦ by subst e; exact ⟨hev, h38, hlt, h39, h23⟩
  refine ⟨_, hA.next (B := B) (P' := EV X fr b q) (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(23, mkAdd64 a39 aof), (39, a39)]) (ex := [])
      (fun _ _ ↦ rfl) hcov (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  intro q hq'
  rw [hBa, List.mem_singleton] at hq'
  subst hq'
  show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := 23) (n := 32) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, eval_mkAdd64]
  show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 +
    BinOp.apply .shl .W64 (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38)
      (BitVec.ofNat 64 5) = _
  rw [h39, h23,
    show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 = g 38 from rfl, hshl]

/-- **The event pushed**, a leaf from `A` (the new event's slot, born) at `B`: the walk writes the
event (`he`) and the length plus one. -/
theorem push_leafE (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(23, 32)] os)
    (hAb : A.born = [2]) (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (EV X fr b q) g st) {S : SState}
    (hok : edgeOk2 [] A B 2 S [(1, 16, 24), (2, 0, 32)] = true)
    (hcov : (A.dirty ++ [(1, 16, 24)]).all (covered [] [] A B) = true)
    (p0 : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (he : EventAt st'.data.dmem (g 23) e)
    (hpc : st'.pc = Host.addrOf (k + B.i)) :
    AtP k X B (PF X fr (b.event e) fun _ ↦ q) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hev, h38, hlt, h39, h23⟩ := hA.p
  have hreg := regions_eq (k := k) (B := A) (rest := [(23, 32)]) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * b.seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size)) 32 p) :=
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
  have hlen : WordAt st'.data.dmem (X.d.sa + 16#64) 8 (b.seg.events.size + 1) := by
    refine wordAt_of_write hm hb1 (o := 16) (n := 8) (by decide) p0 ?_
    show (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 1)).toNat % 2 ^ 64 = _
    have hl : b.seg.events.size + 1 < 2 ^ 64 := by unfold NoWrap at hnwB; omega
    rw [h38, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hl]
  have he' : EventAt st'.data.dmem
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size)) e := by
    rw [← h23]; exact he
  have hY : ∀ p, (InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * b.seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh b.mem.g,
        InRange r.1 r.2 p ∧ (InRange X.d.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X fr (b.event e) (fun _ ↦ q) st'.data := by
    refine stepped_write' H.toHFrame (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (SA.rsp_at hA hg) hk hwY ?_ rfl hbo
      (fun p hp ↦ by
        obtain ⟨r, hr, hin, -⟩ := hY p hp; exact hs.held.isSome_of_regions ⟨r, hr, hin⟩)
    intro σ3 h3 tb3 hs3' e
    subst e
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, h3, rfl, fun _ h ↦ h,
      hs3'.held.event hk hlt (fun p _ h1 h2' ↦ hwY p fun h ↦ h.elim h1 h2') hlen he', hev⟩
    · obtain ⟨-, -, -, h⟩ := hY p hp
      exact h.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · obtain ⟨r, hr, hin, -⟩ := hY p hp
      exact hs3'.held.notOwned p ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hin, -⟩ := hY _ hp
      exact hs3'.held.got r hr l hl i hi hin
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  refine ⟨_, at2_nextO (B := B) (P' := PF X fr (b.event e) fun _ ↦ q) (H' := NoH) hA hm hpc hok SB.fresh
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

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
