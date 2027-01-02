import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Join
import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
import ProverAsm.Witness.ModelLibrary
import ProverX64V3Clmul.Execute.SegRun.Top.HostCtx
import ProverAsm.Heavy

/-!
# P.06: the launch of a dispatch, with the pool set up

The pass of `Pass.lean` before its two segments run: no output has a block yet.

- `quietRo_of`: the call's read-only bytes are none of the pool's;
- `loop_short`, `loop_room`: the texts and the events of the loop's program are few;
- **`launch_goes_met`**: the call of the loop meets all premises of the clause of `P06EventsFixed` from the entry to the launch;
- **`warm_met`**: the launch meets all premises of its clause from the launch to the join, with the pool set up.

Both states are on one host, whose C library is no code but answers as its contracts say (`ModelLibrary.lean`). There is an execution from each of its states. The states are built on `host2`, which has the same labels and addresses.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount segMachine SegOut RunSegs Prediction Arg execDriver prep Walk reach)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverAsm.Contract.Prove.EntryImage (setupObjs)
open Frozen.P06
open Cells1216 (wf)

/-! ## The program of the loop -/

/-- The plan's texts are in its block. -/
theorem loop_short : ShortKit theKit ∧ SegWalk.NoLong theKit.reads :=
  ⟨fun d p plan prog ph h ↦ ⟨[(pl, 2128)], fun q hq ↦ ⟨_, List.mem_cons_self, theKit.shared_sitesReads d p plan prog ph h q hq⟩, by show 2128 + 0 ≤ 2 ^ 38; decide⟩, noLong_plR⟩

/-- Each walk of a segment has room for its events. -/
theorem loop_room : EventsRoom thePlan := fun x p bs i t ht hh hs ↦ by
  obtain ⟨h1, h2⟩ := ProverAsm.Model.Segments.segLists ht
  have h3 : 30 * ProverAsm.Model.Execute.maxSteps + 64 ≤ 2 ^ 40 := by decide
  refine ⟨⟨ProverAsm.Model.Segments.segFits (fun pc hpc ↦ ?_) ht hh hs, ?_, fun k ↦ ?_⟩, (ProverAsm.Model.Segments.segLanes ht).trans (Nat.le_of_lt hs)⟩
  · obtain rfl : pc = 0 := Nat.le_zero.1 hpc
    have e : thePlan.readsAt 0 = theHint.reads + 0 := rfl
    rw [e]
    decide
  · change t.2.2.1.fixups.size + t.2.2.1.pending.size + 64 ≤ _
    omega
  · change (t.2.2.1.links k).length + 64 ≤ _
    have := h1 k
    omega

theorem loopBy0 : LoopBy (St 0) := by
  refine ⟨⟨fun k ↦ ?_, Nat.zero_le _⟩, ?_⟩
  · show (cellsK 0 k).count ≤ _
    have e : cellsK 0 k = .unwritten := by unfold cellsK F; exact ite_eq_right (by omega)
    rw [e]
    exact Nat.zero_le _
  · exact ⟨fun _ ↦ Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ0 σ : RtState} {xb : List Region} {d0 d : DataMem}

local notation "ec" => call2 c σ0 d0

/-- **The state of the pass at the launch.** -/
abbrev LaunchOf (e : SegRun.Top.Ctx) (σ : RtState) (d : DataMem) : Prop := PassOf e [] [] 5 5 (fun _ ↦ 0) σ d

/-- There is one. -/
theorem launch_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) {Q : RtState → List Region → DataMem → Prop} (K : Carried ec Q) (q0 : Q σ0 objB d0) (full : Bool) (h1 : full = true → σ0.tls 1 = 0) :
    ∃ σ d, LaunchOf ec σ d ∧ Q σ (blV ++ (ownV ++ [])) d ∧ (full = true → ProverAsm.Witness.StopRun.Full d) ∧ (full = false → HeapInv σ d 0x12060800) ∧
      ∀ p, (d.get? p).isSome → (d0.get? p).isSome :=
  pass_of R E K q0 full h1 5 5 (fun _ ↦ 0) [] [] (fun _ h ↦ by cases h) (by show 0x12060800 ≤ _; decide) rfl

/-- **The call's read-only bytes are none of the pool's.** -/
theorem quietRo_of {ex : List Region} {exP : List Put} {k u : Nat} {f : Nat → UInt8} (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : PassOf ec ex exP k u f σ d)
    (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ ex)) d) {q : BitVec 64} (hq : RoByte ec q) :
    QuietRo (site ec P σ l d) q := by
  have h0 := (H.so.image q hq).1
  rcases hq with hi | hp | hp
  · obtain ⟨g, -, ho⟩ := R.lib.finish.ro q (.inl hi)
    obtain ⟨m1, m2, m3, -⟩ := H.so.ro_quiet (.inl hi)
    have hn : ¬ EnvW ec q := by
      rintro (h | h | h | ⟨b, hb, hin⟩)
      · exact R.writes hi h
      · exact h0.1 h
      · exact SegRun.Top.not_none h0.2.1 h
      · exact h0.2.2.2 ⟨b, List.mem_append_right _ hb, hin⟩
    have e : c.σ0.tls 0 = (ec).σ0.tls 0 := congrFun E.ok.so.threads.1.symm 0
    have at' : ∀ o ∈ setupObjs, ∀ n ≤ (o.at (c.σ0.tls 0)).2, ¬ InRange (o.at (c.σ0.tls 0)).1 n q := fun o h n hn hin ↦ ho o h (Nat.lt_of_lt_of_le hin hn)
    refine ⟨still_off S.site.2.2 hn g m2 m1 m3, ?_, fun h ↦ ?_⟩
    · rintro (h | h | h)
      · exact at' (.static (topologyLabel, 24)) (by decide +kernel) topoBytes (by show topoBytes ≤ 24; decide) h
      · exact at' (.static (poolLabel, 16)) (by decide +kernel) poolStaticBytes (by show poolStaticBytes ≤ 16; decide) h
      · exact at' (.static (globalPanicCountLabel, 8)) (by decide +kernel) 8 (Nat.le_refl _) h
    · have e1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := S.site.1.ready.1.2.2.2.2.1
      refine at' (.cell (workerIdDtpoffLabel, 8)) (by decide +kernel) 8 (Nat.le_refl _) ?_
      show InRange (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) 8 q
      rw [e, ← S.site.2.1, ← e1]
      exact h
  · have h := S.quiet q hp
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := S.quiet q (Nat.lt_of_lt_of_le hp (by decide))
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The facts of the call.** -/
theorem callFacts (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) : CallFacts ec := ⟨(E.lib R).2.pre, (E.lib R).2.layout, (E.lib R).2.kit⟩

/-- **The launch**, 2006. -/
theorem launched (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) :
    LaunchSeed ec (St 0) (St 0) (St 5) pred 22 (ems 5) blV (ownV ++ []) σ (ec).tb0 obA (machine ec 2006 d) := by
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  have hbs : Pass.bs 22 (SegRun.Top.Ctx.threads ec) = [5, 13, 21] := ec_bs R
  have hT : SegRun.Top.Ctx.threads ec = 2 := R.threads
  have hlive : ∀ b ∈ ownV ++ [], b ∈ σ.live := fun b hb ↦ H.so.live_of_lv (List.mem_append_right _ hb)
  have hr : Has d ((ec).ra, 288, wf (raW stA cnA roA 1 1 5 5 5)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have hpc : Has d (pcA, 16, wf pgA) := H.bytes _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by simp [ownP]))))
  have hcell := cells_of (pt := ptA) (pg := pgA) (cells := cellsK 5) (fun x hx ↦ H.bytes x (List.mem_append_left _ (List.mem_append_left _ (by simp only [blP, List.mem_append]; exact .inl (.inl (.inl (.inl hx)))))))
    (fun i ↦ by unfold cellsK; split <;> (try split) <;> first | decide | (dsimp only; decide))
  have hob := objs_held R E H hcell (fun i hi ↦ cellsK_at (Nat.le_trans (by decide) hi)) (by decide)
  have K := keep_of R E H
  have hheld := own_of H hr
  have a : ∀ x y : Nat, (ec).R + BitVec.ofNat 64 x + BitVec.ofNat 64 y = (ec).R + BitVec.ofNat 64 (x + y) := fun x y ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w : ∀ x y v : Nat, (x + y) % 8 = 0 → x + y + 8 ≤ 2440 → (fW ec 5 ((x + y) / 8)).toNat = v → WordAt d ((ec).R + BitVec.ofNat 64 x + BitVec.ofNat 64 y) 8 v := fun x y v h1 h2 h3 ↦ by
    rw [a]
    exact fr H _ v h1 h2 h3
  obtain ⟨hm, -, -, -, -, -, -, MH, -⟩ := hob
  refine ⟨base_of R E H 2006, ⟨St 5, pass5 rfl rfl hT, prepared.symm⟩, passE5 rfl rfl rfl hT rfl, loopBy0.counts, K, objs_held R E H hcell (fun i hi ↦ cellsK_at (Nat.le_trans (by decide) hi)) (by decide),
    ⟨itOf ec, slots_of H, (congrArg (· + addrOf inTaskDtpoffLabel) (congrFun H.so.threads.1 0)).symm⟩, by rw [hsg]; rfl, K.segs, K.env.1, K.env.2, fun b hb ↦ ⟨hlive b hb, (H.so.apart.2.2 b (hlive b hb)).2.2.2.2.1⟩, ⟨bpA, fr H 112 _ rfl (by decide) rfl, {
        env := fr H 448 _ rfl (by decide) rfl
        op := fr H 1704 _ rfl (by decide) rfl
        base := fr H 704 _ rfl (by decide) rfl
        dc := w 1704 8 _ rfl (by decide) rfl
        bp := fr H 1024 _ rfl (by decide) rfl
        len := by rw [hbs]; exact w 1024 8 _ rfl (by decide) rfl
        pr := w 1024 16 _ rfl (by decide) rfl
        pv := w 1024 24 _ rfl (by decide) rfl
        plo := w 1024 32 _ rfl (by decide) rfl
        ga := w 1024 40 _ rfl (by decide) rfl
        sv := w 1024 48 _ rfl (by decide) rfl
        cv := w 1024 56 _ rfl (by decide) rfl
        pl := w 1024 64 _ rfl (by decide) rfl }, ?_⟩, ⟨_, _, _, pred_of H⟩, .inl ⟨?_, ?_⟩, ⟨hdV, [], rfl, hsg.symm, ?_⟩, ?_⟩
  · rw [hbs]
    intro j hj
    have hbp : Has d (bpA, 24, wf fun j ↦ BitVec.ofNat 64 (5 + 8 * j)) := H.bytes _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by simp [ownP]))))
    have hj : j < 3 := hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact has_word hbp 0 5 rfl (by decide) rfl
    · exact has_word hbp 8 13 rfl (by decide) rfl
    · exact has_word hbp 16 21 rfl (by decide) rfl
  · exact frp H 768 4 1 (by decide) (by decide) (by show (BitVec.ofNat 64 (1 + F 5 * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = 1; decide)
  · rw [hbs, show (768#64 : BitVec 64) = BitVec.ofNat 64 768 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, a]
    exact frp H 772 4 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (1 + F 5 * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = ProverAsm.Model.Segments.parLo pred [5, 13, 21]; decide)
  · have e : (fun b : Region ↦ b ∈ ([] : List Region)) = fun _ ↦ False := funext fun b ↦ propext ⟨fun h ↦ (by cases h), False.elim⟩
    rw [e] at hheld
    exact hheld
  · have hma : Has d ((ec).ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
    have hpt : Has d (ptA, 16, wf pgA) := H.bytes _ (List.mem_append_left _ (List.mem_append_left _ (by simp [blP, pPuts])))
    have F := MH.full.mem
    have e1 : hm.pt.ptr = ptA := BitVec.eq_of_toNat_eq (F.pages.hdr.2.2.symm.trans (has_word hma 8 ptA.toNat rfl (by decide) rfl).2)
    have e2 : ∀ i < 2, hm.pg i = pgA i := fun i hi ↦ by
      have h1 := F.pages.ptr i hi
      rw [e1] at h1
      exact BitVec.eq_of_toNat_eq (h1.2.symm.trans (has_at hpt i (by omega)).2)
    refine ⟨hm.pt, ⟨2, pcA⟩, hm.pg, _, _, ⟨⟨F.pages.hdr, F.pages.len, F.pages.le, F.pages.ptr, F.pages.cell⟩, F.links, F.used, F.usedLe, F.counts⟩, has_vec H.frame 776 ⟨2, pcA⟩ 2 rfl (by decide) rfl rfl rfl (Nat.le_refl _), fun b hb ↦ ?_,
      fun i hi ↦ ?_⟩
    · rw [List.mem_singleton.1 (show b ∈ [(pcA, 16)] from hb), hsg]
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (by simp [vecB])), by decide⟩
    · have hi : i < 2 := hi
      rw [e2 i hi]
      refine ⟨has_at hpc i (by omega), ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · show (pgA 0, 2097152) ∈ blV
        simp [blV]
      · show (pgA 1, 2097152) ∈ blV
        simp [blV]

/-- **The pool at the launch**, for the claims' stack. -/
theorem warm_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ [])) d) :
    WarmLaunch ec { P with Sd := c.rt.budget + 6128 + SegRun.workerFrame, off := off } σ l (ec).tb0 (blV ++ (ownV ++ [])) d c.rt.budget Sw tls (tls + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨A, h0, hh⟩ := S.site
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := R.lib.finish.scr.trans hh.fit.symm
  have ht : (ec).σ0.tls 0 = tls := (congrFun E.ok.so.threads.1 0).trans R.tls0
  have hroom := R.launch.room
  have ro : ∀ q, RoByte ec q → QuietRo (site ec { P with Sd := c.rt.budget + 6128 + SegRun.workerFrame, off := off } σ l d) q := fun q hq ↦ by
    have h := quietRo_of R E H S hq
    exact ⟨⟨h.1.m, offRt_off ho h.1.off, h.1.stk, h.1.it, h.1.pool⟩, h.2⟩
  have hma : Has d ((ec).ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have hls : LinksStatic d (ec).ma := fun ctrl h1 _ ↦ BitVec.eq_of_toNat_eq (h1.2.symm.trans (has_word hma 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl).2)
  have hcell : P.cell = tls + addrOf workerIdDtpoffLabel := by
    have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
    rw [h1, h0, ht]
  exact {
    place := A.withPlace hroom ho
    main := ⟨h0.trans ht, hcell, rfl⟩
    clear := by rw [← ht]; exact S.clear
    writes := (hh.withPlace ho).wr
    reads := ⟨ro, fun ctrl h1 h2 q hq ↦ (ro q (hls.ro ctrl h1 h2 q hq)).1⟩
    room := ⟨Nat.le_refl _, R.worker, hroom⟩ }

end

/-! ## The host whose library answers -/

section
open ProverAsm.Witness.ColdLib

/-- **`host2`'s program beside a C library that answers each call in any way that its contract allows.** -/
@[instance_reducible] noncomputable def hostL (tls : BitVec 64) : Host := hostM (wrt 1312) tls fun _ _ ↦ True

/-- **The premises on the host that the three clauses share**, for the runtime `wrt 1312`, where a worker has 53200 bytes of stack. -/
structure OuterMet [Host] (rt : Runtime) (L Sw : Nat) (tls cell : BitVec 64) (off : Nat) : Prop where
  answers : DispKit.LibraryAnswers rt L tls
  code : DispKit.RuntimeCode rt L Sw tls cell off
  linked : EventsLinked pinnedFns off
  wake : WakeAnswers rt

theorem same_hostL {tls : BitVec 64} : HostSameAt ExecuteMem.code (hostL tls) host2 := same_hostM

/-- **They hold there.** -/
theorem outer_met {tls : BitVec 64} {off : Nat} (hF : @EventsLinked host2 pinnedFns off) : @OuterMet (hostL tls) (wrt 1312) 1312 53200 tls (tls + @addrOf (@instLabelsOfHost host2) workerIdDtpoffLabel) off := by
  have hA : @DispKit.LibraryAnswers (hostL tls) (wrt 1312) 1312 tls := answersM _
  refine @OuterMet.mk (hostL tls) _ _ _ _ _ _ hA ?_ ?_ (@DispKit.LibraryAnswers.wake (hostL tls) _ _ _ hA)
  · have h := codeM (rt := wrt 1312) (tb := tls) (gives := fun _ _ ↦ True) (current2 _) (fun _ ↦ trivial) (DrainWalk.ownFixed_witness _) (Sl := 0) (lib := 0) (Sc := 416) (Sw := 53200) (by omega) (by omega) (Nat.le_refl _) (by
      unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack
      decide) off
    rw [labelsM] at h
    exact h
  · obtain ⟨⟨h1, -⟩, h2, h3, h4, h5⟩ := hF
    refine @EventsLinked.mk (hostL tls) _ _ ⟨h1, fun f hf ↦ (List.mem_append.1 hf).elim (@listM _ _ _ f) (@moreM _ _ _ f)⟩ ?_ ?_ ?_ ?_ <;> rw [labelsM]
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- **There is an execution from each state.** -/
theorem trace_hostL {tls : BitVec 64} (s : MachineState) : ∃ r, @DispKit.Trace (hostL tls) r ∧ r 0 = s := traceM wrt_erase wrt_errno (fun _ h ↦ h.imp fun _ h ↦ ⟨h, trivial⟩) (fun _ _ _ ↦ trivial) s

/-- The stub of `__tls_get_addr` holds its contract also where a directive of the program is data. -/
theorem stub_hostL {tls : BitVec 64} (n : Nat) : @PltJmp (DispKit.cutHost (hostL tls) n) "__tls_get_addr" := @Meets.plt (DispKit.cutHost (hostL tls) n) _ _ _ (@Meets.mask (hostL tls) _ _ _ meetsM _)

/-- **A host with `host2`'s labels and addresses where the outer premises hold**, with the code of `segments::run` at the same places, the stub, and an execution from each state. -/
theorem host_met {tls : BitVec 64} {off : Nat} (hF : @EventsLinked host2 pinnedFns off) : ∃ (K : Host) (_ : HostSameAt ExecuteMem.code K host2), @OuterMet K (wrt 1312) 1312 53200 tls (tls + @addrOf (@instLabelsOfHost host2) workerIdDtpoffLabel) off ∧
    (∀ k, @NativeRustcX64.Placed host2 SegmentsRun.code k → @NativeRustcX64.Placed K SegmentsRun.code k) ∧ (∀ n, @PltJmp (DispKit.cutHost K n) "__tls_get_addr") ∧ ∀ s, ∃ r, @DispKit.Trace K r ∧ r 0 = s :=
  ⟨hostL tls, same_hostL, outer_met hF, fun _ ↦ placedM_at (f := ProverAsm.Witness.Place.Execute4.fSegmentsRun) (ProverAsm.Witness.Place.Lists.in_Execute4 (by simp [ProverAsm.Witness.Place.Execute4.fns])), stub_hostL, trace_hostL⟩

end

/-! ## The premises -/

/-- **All premises of the clause of `P06EventsFixed` from the launch to the join hold together**, with the pool of two threads set up, and an execution from this state; the outer premises too. -/
theorem warm_met : ∃ (_ : Host) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat), OuterMet rt libcStack workerStack tls cell off ∧
    ∃ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
      (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (r : Nat → MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat), (c.threads = 2 ∧ gs.length = 2) ∧
      DispKit.Trace r ∧ r 0 = st ∧ st.data.fsBase = Host.tp ∧
      c.rt = rt ∧ c.σ0.tls 0 = tls ∧ NativeRustcX64.Placed SegmentsRun.code c.k ∧ NativeRustcX64.Placed ExecuteRunClosure0.code kw ∧ CallFacts c ∧ (∃ W, c.E = ExecOnce.topoEnv W) ∧ ShortTexts c ∧ EventsRoom c.plan ∧
      LaunchSeed c s t yp p n es bl own σ tb ob st ∧ RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      WarmLaunch c P σ l tb (bl ++ own) st.data.dmem libcStack workerStack tls cell off := by
  obtain ⟨c, tls, off, Sw, P, l, R, hB, S0⟩ := real_at
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S, -, -⟩ := launch_of R E (warm_carried (E.lib R).2.layout) (E.warm S1) false nofun
  have hb : Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = ProverAsm.Model.Segments.bounds 22 (segmentCount 22 2) := (ec_bs R).trans bounds_eq.symm
  have hrt : c.rt = wrt 1312 := by
    obtain ⟨B, h⟩ := R.rt
    obtain rfl : B = 1312 := by rw [h] at hB; exact hB
    exact h
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := warm_of R E H S
  obtain ⟨K, Q, O, hseg, -, htr⟩ := host_met (tls := tls) R.linked
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨kw, hkw⟩ := @EventsLinked.segRun K _ _ (@OuterMet.linked K _ _ _ _ _ _ O) ExecuteRunClosure0.code (List.mem_append_right _ (.head _))
  obtain ⟨r, hr, h0⟩ := htr (machine (call2 c σ0 d0) 2006 d)
  refine ⟨K, wrt 1312, 1312, 53200, tls, _, off, O, (call2 c σ0 d0).to Q.toHostSame, kw, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ [], σ, _, machine (call2 c σ0 d0) 2006 d, obA, _, [outK 5, outK 13], r, _, l,
    ⟨R.threads, rfl⟩, hr, h0, R.base.trans (congrArg id Q.tp).symm, hrt, (congrFun E.ok.so.threads.1 0).trans R.tls0, hseg _ (E.lib R).2.placed, hkw, ?_, ⟨_, ExecOnce.topoEnv_to Q.toHostSame⟩, ?_, loop_room, ?_, hb ▸ segs_run, ?_⟩
  · rw [CallFacts.hostSame _ _ Q]
    exact callFacts R E
  · rw [ShortTexts.hostSame _ _ Q.toHostSame]
    exact loop_short
  · rw [LaunchSeed.hostSame _ _ Q]
    exact launched R E H
  · rw [WarmLaunch.hostSame _ _ Q.toHostSame]
    exact ⟨w1, w2, w3, w4, w5, by have h1 := w6.1; have h3 := w6.2.2; rw [hB] at h1 h3 ⊢; exact ⟨h1, by show 1312 + 6128 + SegRun.workerFrame ≤ 53200; decide, h3⟩⟩

/-- **All premises of the clause from the entry to the launch hold together**, at the entry, with the pool of two threads set up. -/
theorem launch_goes_met : ∃ (H : Host) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat), OuterMet rt libcStack workerStack tls cell off ∧
    ∃ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState), c.threads = 2 ∧ @PltJmp (DispKit.cutHost H (c.k + 2006)) "__tls_get_addr" ∧ entry.data.fsBase = Host.tp ∧
      c.rt = rt ∧ c.σ0.tls 0 = tls ∧ libcStack + 3344 ≤ c.S ∧ NativeRustcX64.Placed SegmentsRun.code c.k ∧ CallFacts c ∧ LoopBy s ∧
      (Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb entry) ∧
      Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) ∧ prep (execDriver c.plan) c.threads t (.ready p n v) := by
  obtain ⟨c, tls, off, Sw, P, l, R, hB, S0⟩ := real_at
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  have S := E.warm S1
  have hT : (call2 c σ0 d0).threads = 2 := R.threads
  have hrt : c.rt = wrt 1312 := by
    obtain ⟨B, h⟩ := R.rt
    obtain rfl : B = 1312 := by rw [h] at hB; exact hB
    exact h
  obtain ⟨K, Q, O, hseg, hplt, -⟩ := host_met (tls := tls) R.linked
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  refine ⟨K, wrt 1312, 1312, 53200, tls, _, off, O, (call2 c σ0 d0).to Q.toHostSame, St 0, St 0, St 5, pred, 22, ⟨(call2 c σ0 d0).m0, Host.addrOf (call2 c σ0 d0).k⟩, hT, hplt _, R.base.trans (congrArg id Q.tp).symm, hrt, (congrFun E.ok.so.threads.1 0).trans R.tls0,
    by show 1312 + 3344 ≤ c.S; rw [R.stack]; omega, hseg _ (E.lib R).2.placed, ?_, loopBy0, .inl ⟨?_, ?_, rfl, rfl, (congrFun Q.addr _).symm⟩, first,
    by show prep _ c.threads _ _; rw [R.threads]; exact ready⟩
  · rw [CallFacts.hostSame _ _ Q]
    exact callFacts R E
  · rw [Leave.StartPre.hostSame _ _ Q]
    exact (E.lib R).1
  · show @PoolRest K ((call2 c σ0 d0).to Q.toHostSame) (call2 c σ0 d0).σ0 (call2 c σ0 d0).tb0 (call2 c σ0 d0).bl0 (call2 c σ0 d0).m0.dmem
    rw [PoolRest.hostSame _ _ Q.toHostSame]
    exact S.site.rest S.clear E.ok.links (by rw [hT]; decide)

/-- **So the clauses speak of runs with two threads**: the entry comes to a launch of two segments for the first time, and an execution from a launch comes to its join, or to a refused allocation. -/
theorem events_two : (∃ (_ : Host) (c : SegRun.Top.Ctx) (entry : MachineState), c.threads = 2 ∧ DispKit.FirstAt (· = Host.addrOf (c.k + 2006)) (fun st ↦ AllocationAbort st ∨ c.At 2006 st) entry) ∧
    ∃ (_ : Host) (c : SegRun.Top.Ctx) (r : Nat → MachineState), c.threads = 2 ∧ DispKit.Trace r ∧ c.At 2006 (r 0) ∧ ∃ j, AllocationAbort (r j) ∨ c.At 2131 (r j) := by
  constructor
  · obtain ⟨_, rt, lS, wS, tls, cell, off, O, c, s, t, v, p, n, entry, hT, b1, b2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := launch_goes_met
    exact ⟨_, c, entry, hT, ((p06_eventsFixed O.answers O.code O.linked).2.1 c s t v p n entry b1 b2 a1 a2 a3 a4 a5 a6 a7 a8 a9).mono fun _ h ↦ h.imp_right fun ⟨_, _, _, _, _, _, h, _⟩ ↦ h.1.at'⟩
  · obtain ⟨_, rt, lS, wS, tls, cell, off, O, c, kw, s, t, yp, p, n, es, bl, own, σ, tb, st, ob, s', gs, r, P, l, hT, b1, b2, b3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := warm_met
    obtain ⟨j, -, h, -⟩ := ((p06_eventsFixed O.answers O.code O.linked).2.2 c kw s t yp p n es bl own σ tb st ob s' gs r O.wake b1 b2 b3 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).1 P l a11
    exact ⟨_, c, r, hT.1, b1, b2 ▸ a9.1.at', j, h.imp_right fun ⟨_, _, _, _, h⟩ ↦ h.1.ran.base.at'⟩

#guard_axioms warm_met
#guard_axioms launch_goes_met
#guard_axioms events_two

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
