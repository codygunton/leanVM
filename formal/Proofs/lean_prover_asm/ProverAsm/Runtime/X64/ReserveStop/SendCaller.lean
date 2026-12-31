module

public import ProverAsm.Bus.X64.BalanceCallees.Send
public import ProverAsm.Runtime.X64.ReserveStop.Caller
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.BalanceCallees.Send
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSend

/-!
# `ProverState::send`, with the stops of its reserve call told apart

`send_stop`: `send(ps, &words)`, with the premises of `send_spec`, either returns as `SendSpec`
says (`Send.Ret`), or reaches the call of `do_reserve_and_handle` (placed at `kr`, return address
`k + 28`, RDX `24`, RDI the proof's `Vec` header) with the reserve's precondition on the live header,
and from that state the arms of `reserve_stop` hold (`ReserveCases`): the sum overflows, the
capacity is `2^63` or more, or the allocator is entered and returns null (`handle_error`, RDI `1`)
or a block (the run goes on to `send`'s return). No other stop: the stops of the room-case path are
none, and the stops of the reserve are those of its arms.

The walks of `send` are `Send.lean`'s (`post_step`, `slot_exit`, `to_slot`, `entry_at`); this module
repeats only the entry walk's leaf proofs, to replace `ReserveSpec` by `reserve_cases` at the call.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Transcript.X64Tier ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Transcript.ProverStateSend (code)
open NativeRustcX64.Hasher (ite_pos' ite_neg')
open ProverAsm.Statement.Transcript
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists wfro_of)
open ProverAsm.Runtime.X64.ReserveStop (reserve_cases ReserveCases ResReturn)
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

sym_walk wEntryC := run code jt cuts entry.i entry.S

abbrev σSlotC : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.load 1 248 8) (.load 1 256 8)), (23, .load 1 256 8)]

abbrev σWordsC : List (Nat × Sym) :=
  [(19, .load 2 0 8), (20, .load 2 8 8), (21, .load 2 16 8)]

theorem room_edgeC : edgeOk2 (σWordsC ++ σSlotC) entry slot 3 wEntryC.S1 [(0, 0, 48)] = true := by
  decide +kernel

theorem room_covC :
    (entry.dirty ++ [(0, 0, 48)]).all (covered (σWordsC ++ σSlotC) [] entry slot) = true := by
  decide +kernel

theorem call_okC :
    callOk2 σWordsC [] [] entry post 3 wEntryC.S0 [(0, 0, 48)] [(1, 240, 256)] [] = true := by
  decide +kernel

theorem call_covC :
    (entry.dirty ++ [(0, 0, 48)] ++ [(1, 240, 256)]).all (covered σWordsC (exOf [] []) entry post) = true := by
  decide +kernel

theorem w0_limC : writesWithin wEntryC.S0 [(0, 0, 48)] = true := by decide +kernel

theorem w1_limC : writesWithin wEntryC.S1 [(0, 0, 48)] = true := by decide +kernel

theorem call_regsC : wEntryC.S0.reg .rsp = some (.ptr 0 0) ∧ wEntryC.S0.reg .rdi = some (.ptr 1 240) ∧
    wEntryC.S0.reg .rsi = some (.load 1 256 8) ∧ wEntryC.S0.reg .rdx = some (.lit 24) := by
  decide +kernel

@[expose] public section

/-- **`send`'s result**: it returned as `SendSpec` says, or it is at the entry of its reserve call
with the reserve's arms. -/
def SendRes [Host] (k kr kf : Nat) (c : PsCall) (S Sr : Nat) (bs : List UInt8)
    (st : MachineState) : Prop :=
  Ret c S bs st ∨
  (st.pc = Host.addrOf kr ∧ retOf st.data = Host.addrOf (k + 28) ∧ (reg st.data .rdx).toNat = 24 ∧
    reg st.data .rdi = c.ps + BitVec.ofNat 64 proofOff ∧
    ReservePreFor 1 1 false c.rt Sr c.σ c.h.proof st.data ∧
    ReserveCases kr kf c.h.proof (Ret c S bs) st)

end

section
variable [Host] {k : Nat} {c : PsCall} {S : Nat} {bs : List UInt8}

/-- **From the entry**, with the reserve's arms at its call. -/
theorem entry_stepC {kr kf Sr Sa : Nat} (hp : Placed code k) (he : Entry c S bs)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec c.rt Sa) (hre : ReallocSpec c.rt Sa) (hSa : Sa + 80 ≤ Sr) (hSr : Sr + 48 ≤ S) :
    Eventually (step1 Host.exe) (SendRes k kr kf c S Sr bs) ⟨c.m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) he).toRel (rel := rtRel fun p => c.σ.own p ∨ InRegions c.old p)
  set E := entry.envAt k (g0 c.m0) c.m0 with hE
  have hregE : E.regions =
      [(rspOf c.m0 - BitVec.ofNat 64 48, 56), (c.ps, psSize), (reg c.m0 .rsi, 24)] := by
    show entry.regions (g0 c.m0) = _
    rw [entry_regions, g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl,
      show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg, g0_reg]
  have hreg0 : E.regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 48, 56) := by rw [hregE]; rfl
  have hreg1 : E.regions[1]? = some (c.ps, psSize) := by rw [hregE]; rfl
  have hb1 : E.base 1 = c.ps := Env.base_eq hreg1
  have hb2 : E.base 2 = reg c.m0 .rsi := by
    show ((entry.regions (g0 c.m0))[2]?.map (·.1)).getD 0 = _
    rw [entry_regions]
    exact g0_reg c.m0 .rsi
  have hlo := vec_loads (E := E) he.pre.ps.2.1 hb1
  have hle := he.pre.ps.2.1.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hwordsE : BytesAt E.mem0 (E.base 2) bs := by rw [hb2]; exact he.words
  have hL : ∀ g' : Nat → BitVec 64, g' 19 = E.load 2 0 8 → g' 20 = E.load 2 8 8 →
      g' 21 = E.load 2 16 8 → Lanes bs g' := fun g' e19 e20 e21 t ht => by
    rw [e19, e20, e21]
    exact ⟨(byteOf_load_bytes (o := 0) hwordsE ht (by rw [he.len]; omega)).trans (by rw [Nat.zero_add]),
      byteOf_load_bytes hwordsE ht (by rw [he.len]; omega),
      byteOf_load_bytes hwordsE ht (by rw [he.len]; omega)⟩
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have hfb := he.fb_toNat
  have hstk := he.stk_toNat
  have nP := he.pre.nP
  -- what the walk writes before a call or `slot`: the frame, the scratch stack
  have fw : ∀ {Sy : SState} {d : MachineData}, Match E Sy d → writesWithin Sy [(0, 0, 48)] = true →
      SameOutside c.m0.dmem d.dmem (scratch c.m0 S) := fun hm hw =>
    (hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, hlo', hhi⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hreg0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine he.frame_scratch ?_
      rw [inRange_iff (by have := he.nF; unfold NoWrap at this; omega)]
      simp only at hlo' hhi
      omega
  have hfs : ∀ {d : DataMem}, SameOutside c.m0.dmem d (scratch c.m0 S) → FsAt d c.ps c.sponge :=
    fun hso => FsAt.keep he.pre.ps.1 hso fun i hi h =>
      not_inRange_of_apart (Apart.symm he.pre.aSP) nP he.pre.stk_apart.1
        (by simp only [stateSize, psSize] at hi ⊢; omega) (PsPre.scratch_stk h)
  refine At2.walk hp hA wEntryC ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  swap
  · -- room for the words: `slot`
    have hso0 := fw hm w1_limC
    have hk : Kept c.m0.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hroom : c.proof.length + 24 ≤ c.h.proof.cap.toNat := by
      have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc1
      rw [hlo.1, hlo.2.2] at hc1
      exact room_of hle hc1
    have hmid := (push_room he.pre hk (hso0.mono fun _ h => .inl h) (hfs hso0) hroom).toRt
    refine (slot_exit hp he (to_slot he hA hm hpc room_edgeC room_covC (by decide) hmid ?_ hlo.2.2
      (hL _ rfl rfl rfl) (hm.df.trans hA.p))).mono fun _ h => .inl h
    show BinOp.apply .add .W64 (E.load 1 248 8) (E.load 1 256 8) = _
    rw [hlo.2.1, hlo.2.2]
    rfl
  · -- no room: `do_reserve_and_handle`, then `post`
    have hso0 := fw hm w0_limC
    have hk : Kept c.m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    obtain ⟨rsp0, rdi0, rsi0, rdx0⟩ := call_regsC
    have hrsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 48 :=
      (hm.regs .rsp _ rsp0).trans ((eval_ptr (sz := 56) hreg0 0).trans (BitVec.add_zero _))
    have hrdi : reg st1.data .rdi = c.ps + BitVec.ofNat 64 proofOff :=
      (hm.regs .rdi _ rdi0).trans (eval_ptr (sz := psSize) hreg1 240)
    have hrsi : (reg st1.data .rsi).toNat = c.proof.length := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi0]
      show (E.load 1 256 8).toNat = _
      rw [hlo.2.2, BitVec.toNat_ofNat]
      omega
    have hrdx : (reg st1.data .rdx).toNat = 24 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
      rfl
    have hr1N : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 48 := by rw [hrsp, hfb]
    have hr1SN : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - 48 - Sr := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr1N]
      omega
    have hsc0 : ∀ p, scratch st1.data Sr p → scratch c.m0 S p := fun p h => by
      unfold scratch at h ⊢
      exact inRange_sub h (by rw [hr1SN, hstk]; omega) (by rw [hr1SN, hstk]; omega)
    have hin : ∀ p, scratchRet st1.data Sr p → InRange (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 p :=
      fun p h => by
        unfold scratchRet at h
        exact inRange_sub h (by simp only [stackRegion]; rw [hr1SN, hstk]; omega)
          (by simp only [stackRegion]; rw [hr1SN, hstk]; omega)
    have hpre := reserve_pre he.pre hk (hso0.mono fun _ h => .inl h) (hm.df.trans hA.p)
      (by rw [hr1N]; omega) (by rw [hr1N]; omega) hin hrdi hrsi (by rw [hr1N]; have := he.pre.2.1; omega)
    let Rc : BitVec 64 → Prop := fun a => c.σ.own a ∨ scratch st1.data Sr a ∨ InRegions c.old a ∨
      (st1.data.dmem.get? a).isNone
    -- the call's footprint misses the regions
    have nRc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
        ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i) := by
      have nRcQ : ∀ {q : Region}, Clear c q →
          Apart q.1 q.2 (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 →
          ∀ i < q.2, ¬Rc (q.1 + BitVec.ofNat 64 i) := fun hq hs i hi h => by
        obtain ⟨hnw, hmap, hno, hold⟩ := hq
        rcases h with h | h | ⟨r, hr, h⟩ | h
        · exact hno i hi h
        · exact not_inRange_of_apart hs hnw he.pre.stk_apart.1 hi (PsPre.scratch_stk (hsc0 _ h))
        · exact not_inRange_of_apart (hold r hr) hnw (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hi h
        · have := hk _ (hmap i hi)
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      intro r b n hr i hi
      match r, hr with
      | 0, hr =>
        rw [hreg0, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hin' := he.frame_in (inRange_add _ hi)
        intro h
        rcases h with h | h | ⟨r, hr, h⟩ | h
        · exact he.pre.stkNO _ hin' h
        · unfold scratch InRange at h
          rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hfb, hr1SN] at h
          omega
        · obtain ⟨j, hj, he'⟩ := InRange.exists hin'
          rw [he'] at h
          exact not_inRange_of_apart (he.pre.aSB r (PsPre.old_mem r hr)) he.pre.stk_apart.1
            (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hj h
        · have := hk _ (he.pre.stk_mapped hin')
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      | 1, hr =>
        rw [hreg1, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact nRcQ he.pre.clear_ps (Apart.symm he.pre.aSP) i hi
      | 2, hr =>
        have hr2 : E.regions[2]? = some (reg c.m0 .rsi, 24) := by rw [hregE]; rfl
        rw [hr2, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact nRcQ he.clear_x (Apart.symm (he.pre.stk_apart.2 _ (List.mem_cons_self ..))) i hi
      | r + 3, hr => rw [hregE] at hr; simp at hr
    have hcont : ∀ r : MachineState, r.pc = Host.addrOf (k + 28) → rspOf r.data = rspOf st1.data + 8#64 →
        ReservePostFor 1 1 c.rt Sr c.σ c.h.proof st1.data r.data →
        ∃ g', At2 k c.m0 48 (Out c S) NoH post (Pp c S bs) g' r
          (rtRel fun p => c.σ.own p ∨ InRegions c.old p) := by
      intro r hpc2 hsp2 hq
      refine ⟨_, At2.call_result (Qc := fun m m' => ReservePostFor 1 1 c.rt Sr c.σ c.h.proof m m')
        hA hm rfl (σ := σWordsC) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 48)])
        (clim := [(1, 240, 256)]) (cp := []) (Rc := Rc) call_okC hpc2 hsp2 hq ?_⟩
      intro st2 hq
      have hq' := hq
      obtain ⟨σ', h', hrp, -, -, -, -, -, -, -, -, -, -, -, hdf2⟩ := hq'
      refine ⟨⟨hrp.frame.mono fun a ha => ?_, fun a ha => ?_, nRc,
        (RtPostGive.keepGive (Gr := fun p => InRegions c.old p) hrp).map_rt
          (f := fun R a => Rc a ∧ (R a ∨ Unm c.m0 a))
          (fun a h => h.elim (fun h => ⟨.inl h, .inl (.inl h)⟩)
            fun h => ⟨.inr (.inr (.inl h)), .inl (.inr h)⟩),
        hrp.regs⟩, (fun _ hc => by cases hc),
        fresh2_none (by decide), (fun _ hq => by cases hq), align_bound he rfl,
        (fun a hh => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) call_covC (hh.elim id False.elim))),
        ⟨push_grow_rt he.pre hk (hso0.mono fun _ h => .inl h) (hfs hso0) hsc0 hrdi hrsi hrdx (by decide) hq,
          hL _ rfl rfl rfl, hdf2⟩⟩
      · rcases ha with h | h | (h | h) | h
        · exact .inr (.inl (.inl h))
        · exact .inr (.inl (.inr (.inl h)))
        · rw [hrdi] at h
          refine .inl ⟨(1, 240, 256), List.mem_singleton_self _, c.ps, psSize, hreg1, ?_⟩
          unfold NoWrap at nP
          have hpN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
            toNat_add_ofNat _ _ (by simp only [proofOff, psSize] at nP ⊢; omega)
          rw [inRange_iff (by rw [hpN]; simp only [psSize] at nP; omega), hpN] at h
          simp only
          omega
        · exact .inr (.inl (.inr (.inr (.inl h))))
        · exact .inr (.inl (.inr (.inr (.inr h))))
      · rcases ha with h | h | h | h
        · exact .inl (.inl h)
        · refine .inl (.inr (.inl ?_))
          unfold scratch at h
          exact inRange_sub h (by rw [hr1SN, hstk]; omega) (by rw [hr1SN, hstk]; omega)
        · exact .inl (.inr (.inr h))
        · exact .inr (none_of_kept hk h)

    have hK : ∀ r, ResReturn c.rt Sr c.σ c.h.proof st1.data r →
        Eventually (step1 Host.exe) (Ret c S bs) r := by
      intro r ⟨hpc2, hsp2, hq⟩
      obtain ⟨g', hA2⟩ := hcont r (hpc2.trans hpc.2) hsp2 hq
      exact post_step hp he hA2
    have hpcr : st1.pc = Host.addrOf kr := hpc.1.trans (hpr.label (j := 0) rfl)
    exact .done st1 (.inr ⟨hpcr, hpc.2, hrdx, hrdi, hpre,
      reserve_cases hpr hpf hmal hre hSa hpcr hpre hK⟩)

/-- **`ProverState::send`, per path**: with the premises of `send_spec`, the run returns as
`SendSpec` says or is at its reserve call with the arms of `reserve_stop`. -/
theorem send_stop {kr kf Sr Sa : Nat} (hp : Placed code k) {rt : Runtime}
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sa) (hre : ReallocSpec rt Sa) (hSa : Sa + 80 ≤ Sr) (hSr : Sr + 48 ≤ S) :
    ∀ σ sponge proof openings h bs m, SendPre rt S σ sponge proof openings h bs m →
      Eventually (step1 Host.exe)
        (SendRes k kr kf ⟨rt, S, σ, sponge, proof, openings, h, m⟩ S Sr bs) ⟨m, Host.addrOf k⟩ := by
  intro σ sponge proof openings h bs m ⟨hpre, hlen, hbs⟩
  exact entry_stepC (c := ⟨rt, S, σ, sponge, proof, openings, h, m⟩) hp ⟨hpre, hlen, hbs, by omega⟩
    hpr hpf hmal hre hSa hSr

end

end

end ProverAsm.Bus.X64.BalanceCallees.Send
