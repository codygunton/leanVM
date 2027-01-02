module

public import ProverAsm.Bus.X64.Table.Prove.Send.Push
public import ProverAsm.Runtime.X64.ReserveFs
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Send.Walks
import all ProverAsm.Bus.X64.Table.Prove.Send.Walks
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A value is absorbed in the sponge (5323 to 5307 or 5392)

`store`: with fewer than four scalars waiting, the code stores the value in the sponge's state, grows the proof if it has no room, and writes the value's bytes (`push`); or the growth was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr psSize reserveSym)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Mle (F192.ofE)
open NativeRustcProverX64.Transcript.Observe (stored)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- The proof has no room for a value. -/
abbrev fullS : SBool := .or (.cmp .ult .W64 (.bin .sub .W64 (.var 27) (.var 29)) (.lit 23)) (.cmp .eq .W64 (.bin .sub .W64 (.var 27) (.var 29)) (.lit 23))

/-- What the two leaves of the walk with `n` scalars waiting have alike. -/
def BothOk (n : Nat) (S : SState) : Bool :=
  decide (S.reg .rbp = some (.var 18)) && writesWithin S [(0, 0, 8), (1, 0, 240)] && decide (S.reg .rsi = some (.var 29)) && decide (S.reg .r13 = some (.var 21)) && decide (S.reg .r14 = some (.var 20)) &&
    decide (S.reg .r15 = some (.var 24)) && decide (S.reg .rbx = some (.var 25)) && decide (S.reg .r12 = some (.var 26)) &&
    (List.range 240).all fun j ↦ decide (findWrite 1 j S.mem = stored (.lit (n + 1)) (.var 24) (.var 25) (.var 26) n j)

/-- The leaves of the walk: `A` at the call of the growth, `B` past the test. -/
def StoreOk (n : Nat) (A B : SState) : Bool :=
  BothOk n A && BothOk n B && decide (A.reg .rsp = some (.ptr 0 (0 : Nat))) && decide (B.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (A.reg .rdi = some (.ptr 1 240)) && decide (A.reg .rdx = some (.lit 24))

/-- The walk, with `n` scalars waiting. -/
def StoreWalk (n : Nat) : Prop :=
  ∃ A B, run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [5338, 5589] 5323 (storeT n).S = some [⟨[(fullS, true)], A, .call reserveSym 5357⟩, ⟨[(fullS, false)], B, .at 5338⟩] ∧ StoreOk n A B = true

theorem storeWalk : ∀ n < 4, StoreWalk n
  | 0, _ => ⟨_, _, wStore0, by decide +kernel⟩
  | 1, _ => ⟨_, _, wStore1, by decide +kernel⟩
  | 2, _ => ⟨_, _, wStore2, by decide +kernel⟩
  | 3, _ => ⟨_, _, wStore3, by decide +kernel⟩

theorem grow_ok : (QuietAt wGrow.S0 8 [] && decide (wGrow.S0.reg .rsi = some (.var 29)) && decide (wGrow.S0.reg .r13 = some (.var 21)) && decide (wGrow.S0.reg .r14 = some (.var 20)) &&
    decide (wGrow.S0.reg .r15 = some (.var 24)) && decide (wGrow.S0.reg .rbx = some (.var 25)) && decide (wGrow.S0.reg .r12 = some (.var 26))) = true := by decide +kernel

theorem reserve_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains reserveSym = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- **The value is absorbed, and its bytes are written.** -/
public theorem store [Host] {c : TCall} {k i j n Sr : Nat} {σ' σ2 : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp sp2 : Sponge}
    {bytes : List UInt8} {pv pv2 : VecHdr} {m : MachineData} {s0 st : MachineState} (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hres : ReserveFull AllocAbort c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S)
    (h : SendCut c i j σ' lines P d res cb ev sp bytes pv m) {x : E} (hxe : (evalsAt d i)[j]? = some x) (M : Mid c i j σ2 lines P res cb ev x sp2 bytes pv2 m st.data) (hob : observed sp2 x = observed sp x)
    (hn : n < 4) (hnl : sp2.pending.length = n) (hpc : st.pc = Host.addrOf (k + 5323)) (hdi : reg st.data .rdi = BitVec.ofNat 64 n) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ Next c k i j lines P d res cb ev st ∨ TableRefused k s0 st) st := by
  obtain ⟨A, B, hw, ok⟩ := storeWalk n hn
  simp only [StoreOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨okA, okB⟩, spA⟩, spB⟩, diA⟩, dxA⟩ := ok
  have hF := h.finals
  let ps := reg c.m0 .r8
  let len := (c.a.ps.proof ++ bytes).length
  have hk := M.kept
  have hT := M.tr
  have hps : (ps, psSize) ∈ ownWrites c := (psIn c).state
  have hpsw : NoWrap ps psSize := rw_wrap H hps
  have hseen := rw_seen H hk hps (Nat.succ_pos _)
  have hle : len ≤ pv2.cap.toNat := hT.2.2.1.1.2.2.2
  have hlen : len < 2 ^ 61 := by
    by_cases h0 : pv2.cap = 0
    · rw [h0] at hle
      exact Nat.lt_of_le_of_lt hle (by decide)
    · have := (own_live hk (b := (pv2.ptr, 1 * pv2.cap.toNat)) (List.mem_append_right _ (by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _))).2.2.2.1
      simp only [Nat.one_mul] at this
      omega
  have hbp : reg st.data .rbp = rspOf c.m0 - 8#64 := M.stay.rbp.trans hF.body.rbp
  have w0 := hF.words0.stay M.stay
  have wC := h.words.stay M.stay
  let vs : List (BitVec 64) := [ps, off ev.1 (24 * j), BitVec.ofNat 64 i, 0, 0, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2, pv2.cap, 0, BitVec.ofNat 64 len]
  let env := (storeT n).envAt k (gh c vs) st.data
  have hrs : (storeT n).regions (gh c vs) = frameReg c.m0 :: [(ps, psSize)] := rfl
  have hsn : ∀ r ∈ [(ps, psSize)], Seen c.S c.m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hseen
  have hsep : SepRo (storeT n).ro 1 [(ps, psSize)] := ⟨trivial, trivial⟩
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval env) (storeT n).regs :=
    ⟨(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbp, hdi, M.r14, M.r13, M.r15, M.rbx, M.r12, trivial⟩
  have hv := hT.2.2.1.1
  have e240 : (Sym.ptr 1 240).eval env = ps + BitVec.ofNat 64 240 := rfl
  have hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env)) (storeT n).words :=
    ⟨frame_in H hrs (.of w0.ps (congrArg BitVec.toNat (add_ofInt_zero ps))), frame_in H hrs (.of wC.proof rfl), .ofNat (hnl ▸ (fs_words hT.2.1 hseen.map hT.1).1), .of hv.1 rfl,
      .ofNat (by have := hv.2.2.1; rwa [BitVec.add_assoc] at this), trivial⟩
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st5 : MachineState) (o f' : Nat), BothOk n lf.S = true → lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = depth c.m0 + 8 → lf.Holds env k st5 →
      KeptC c f' σ2 lines (held c P res cb ev ++ pv2.block 1) st5.data ∧ StayW c [] lim (held c P res cb ev) m st5.data ∧ TranscriptIn σ2 st5.data.dmem ps c.a.ps (observed sp x) bytes pv2 ∧
        reg st5.data .rsi = BitVec.ofNat 64 len ∧ reg st5.data .r13 = BitVec.ofNat 64 i ∧ reg st5.data .r14 = off ev.1 (24 * j) ∧ reg st5.data .r15 = (F192.ofE x).c0 ∧ reg st5.data .rbx = (F192.ofE x).c1 ∧
        reg st5.data .r12 = (F192.ofE x).c2 := by
    intro lf st5 o f' hok hsp hof hl5
    simp only [BothOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨o2, o3⟩, qsi⟩, q13⟩, q14⟩, q15⟩, qbx⟩, q12⟩, hfw⟩ := hok
    have hwf := tmpl_wf (k := k) H hk hrs hsn hsep
    obtain ⟨k5, r5, f5, q5⟩ := leaf_put (f' := f') H hk hbp hrs hsn hsep hl5 hsp hof o2 (lim := [(1, 0, 240)]) o3 fun p hm ↦ by
      rw [List.mem_singleton.mp hm]
      refine ⟨by decide, fun b n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
      exact ⟨by decide, fun q hq ↦ .inl ⟨_, hps, hq⟩⟩
    have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ (ps.toNat ≤ q.toNat ∧ q.toNat < ps.toNat + 240) → st5.data.dmem.get? q = st.data.dmem.get? q := fun q hq h1 ↦ q5 q hq fun p hm b n hb ↦ by
      rw [List.mem_singleton.mp hm] at hb ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
      exact h1
    have inps : ∀ q, ps.toNat ≤ q.toNat ∧ q.toNat < ps.toNat + 240 → InRange ps psSize q := fun q hq ↦ (inRange_iff hpsw).mpr (by have e : psSize = 288 := rfl; omega)
    have sblk : OwnSame (held c P res cb ev ++ pv2.block 1) st.data.dmem st5.data.dmem := fun b hb q hq ↦ same q (hk.own_stk H hb hq) fun hx ↦ hk.own_rw H hb hq ⟨_, hps, inps q hx⟩
    have s5 : StayW c [] [] (held c P res cb ev) st.data st5.data := ⟨r5, f5, sblk.sub fun _ hb ↦ List.mem_append_left _ hb, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩
    have hod := (open_facts hk hT).1
    have hfs := fsAt_store (env := env) hl5.1 hwf (r := 1) (b := ps) (sz := psSize) rfl (by decide) hT.2.1 hnl hn hfw rfl rfl rfl
    refine ⟨k5, M.stay.trans s5 fun _ h ↦ h, hob ▸ sponge_put hT ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hT.1) hfs fun q hq ↦ ?_, tmpl_reg hl5 qsi, tmpl_reg hl5 q13, tmpl_reg hl5 q14,
      tmpl_reg hl5 q15, tmpl_reg hl5 qbx, tmpl_reg hl5 q12⟩
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨t, ht, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have e : psSize = 288 := rfl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine same _ (fun hx ↦ H.stk_blocks hx (inl_reg ⟨_, hps, inRange_lt' (by show _ < psSize; omega)⟩)) fun hx ↦ ?_
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at hpsw; omega)] at hx
      omega
    · unfold TranscriptTier.PsHeap.blocks at hb
      rw [List.append_assoc] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact sblk b (List.mem_append_right _ hb) q hq
      · exact same q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨_, (psIn c).opens b hb, hq⟩)) fun hx ↦ not_both_of_apart ((List.pairwise_cons.mp hod.2).1 b hb) hpsw (hod.1 b (List.mem_cons_of_mem _ hb)) (inps q hx) hq
  -- The test.
  have test : fullS.eval env = decide (pv2.cap.toNat < len + 24) := by
    show (CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 pv2.cap (BitVec.ofNat 64 len)) (BitVec.ofNat 64 23) || CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 pv2.cap (BitVec.ofNat 64 len)) (BitVec.ofNat 64 23)) = _
    have e : (pv2.cap - BitVec.ofNat 64 len).toNat = pv2.cap.toNat - len := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega)]; exact hle), ofNat_word (by omega)]
    rw [sub64, ult64, eq64, e, show (BitVec.ofNat 64 23).toNat = 23 from rfl, ← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with hx | hx
      · omega
      · have := congrArg BitVec.toNat hx
        rw [e, show (BitVec.ofNat 64 23).toNat = 23 from rfl] at this
        omega
    · rcases Nat.lt_or_ge (pv2.cap.toNat - len) 23 with h1 | h1
      · exact .inl h1
      · exact .inr (BitVec.eq_of_toNat_eq (by rw [e, show (BitVec.ofNat 64 23).toNat = 23 from rfl]; omega))
  refine tmpl_walk (A := storeT n) H hk hp hw hrs hsn hsep hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨rfl, trivial, trivial⟩ hr ⟨fun st1 hl1 r1 ↦ ?_, fun st1 hl1 r1 ↦ ?_, trivial⟩
  -- The proof grows.
  · obtain ⟨k1, s1, t1, x1, x2, x3, x4, x5, x6⟩ := key ⟨[(fullS, true)], A, .call reserveSym 5357⟩ st1 0 (depth c.m0 + 8) okA spA (by omega) hl1
    have hfull : pv2.cap.toNat < len + 24 := by
      have hc : fullS.eval env = true := hl1.2.1.1
      rw [test] at hc
      exact of_decide_eq_true hc
    have lsi : (reg st1.data .rsi).toNat = len := by rw [x1]; exact ofNat_word (by omega)
    refine reserve_step (l1 := held c P res cb ev) (l2 := []) (n := 24) H hres hSr (psIn c) (by rw [List.append_nil]; exact k1) hl1.2.2.1 ((tmpl_reg hl1 diA).trans e240) lsi (congrArg BitVec.toNat (tmpl_reg hl1 dxA)) hfull
      (by show len + 24 < _; omega) t1 r1 (fun st2 hr2 hab ↦ .inr (refused_sub reserve_sub r1 hl1.2.2.1 hr2 hab)) fun st2 σ3 pv3 k2 a2 hroom _ t2 ↦ ?_
    rw [List.append_nil] at k2 a2
    have s2 : StayW c [] [] (held c P res cb ev) st1.data st2.data := .after a2
    have s12 := s1.trans s2 fun _ h ↦ h
    have w2 := hF.words0.stay s12
    let vs2 : List (BitVec 64) := [ps, off ev.1 (24 * j), BitVec.ofNat 64 i, 0, 0, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2, 0, 0, BitVec.ofNat 64 len]
    have hrs2 : growT.regions (gh c vs2) = frameReg c.m0 :: [(ps, psSize)] := rfl
    have gok := grow_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at gok
    obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := gok
    refine table_walk H k2 (s12.rbp.trans hF.body.rbp) hp wGrow hrs2 ⟨rw_seen H k2 hps (Nat.succ_pos _), trivial⟩ ⟨trivial, trivial⟩ (a2.pc.trans hl1.2.2.2) rfl
      ⟨(a2.regs .r14 rfl).trans x3, (a2.regs .r13 rfl).trans x2, (a2.regs .r15 rfl).trans x4, (a2.regs .rbx rfl).trans x5, (a2.regs .r12 rfl).trans x6, trivial⟩
      ⟨frame_in H hrs2 (.of w2.ps (congrArg BitVec.toNat (add_ofInt_zero ps))), .ofNat (by have := t2.2.2.1.1.2.2.1; rwa [BitVec.add_assoc] at this), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨trivial, trivial⟩ a2.reach ⟨⟨8, [], depth c.m0, g1, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    exact push he H hp h hxe ⟨k3, s12.trans (s3.weak.sub fun _ hb ↦ List.mem_append_left _ hb) fun _ h ↦ h, s3.transcript he H t2 k3 fun b hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩, tmpl_reg hl3 g3, tmpl_reg hl3 g4,
      tmpl_reg hl3 g5, tmpl_reg hl3 g6, tmpl_reg hl3 g7⟩ hl3.2.2 (tmpl_reg hl3 g2) hroom r3
  -- The proof has room.
  · obtain ⟨k1, s1, t1, x1, x2, x3, x4, x5, x6⟩ := key ⟨[(fullS, false)], B, .at 5338⟩ st1 8 (depth c.m0) okB spB (by omega) hl1
    have hroom : len + 24 ≤ pv2.cap.toNat := by
      have hc : fullS.eval env = false := hl1.2.1.1
      rw [test] at hc
      exact Nat.le_of_not_lt (of_decide_eq_false hc)
    exact push he H hp h hxe ⟨k1, s1, t1, x2, x3, x4, x5, x6⟩ hl1.2.2 x1 hroom r1

#guard_axioms store

end ProverAsm.Bus.X64.Table.Prove.Send
