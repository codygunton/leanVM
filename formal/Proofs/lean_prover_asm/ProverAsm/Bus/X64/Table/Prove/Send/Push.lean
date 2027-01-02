module

public import ProverAsm.Bus.X64.Table.Prove.Put
public import ProverAsm.Bus.X64.Table.Prove.Send.Model
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Send.Walks
import all ProverAsm.Bus.X64.Table.Prove.Send.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A value's bytes at the proof's end (5338 to 5307 or 5392)

`Mid`: what the run has of the loop's head inside an iteration. `push`: with the value in the sponge and room in the proof, the code writes the value's bytes, and goes to the next value or out of the loop.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr psSize)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the loop writes: a limb that it saves, and the challenge that it does not use. -/
abbrev lim : List (Nat × Nat) := [(384, 392), (704, 728)]

/-- The blocks that the frame holds in the loop, but for the proof's. -/
abbrev held (c : TCall) (P : Ptrs) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) : List (BitVec 64 × Nat) := P.blocks c.a.n ++ evalBlocks res cb ev

/-- **After value `j`**: at the next value, or all are sent. -/
def Next [Host] (c : TCall) (k i j : Nat) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) (st : MachineState) : Prop :=
  At k 5307 (fun m ↦ ∃ σ'' sp bytes pv, SendCut c i (j + 1) σ'' lines P d res cb ev sp bytes pv m) st ∨ At k 5392 (fun m ↦ ∃ σ'' sp bytes pv, SentCut c i σ'' lines P d res cb ev sp bytes pv m) st

/-- **Inside an iteration** that began at `m`: the limbs of the value `x` are in registers; the transcript has the sponge `sp` and `bytes` more in the proof. -/
structure Mid [Host] (c : TCall) (i j : Nat) (σ'' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) (x : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m m' : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ'' lines (held c P res cb ev ++ pv.block 1) m'
  stay : StayW c [] lim (held c P res cb ev) m m'
  tr : TranscriptIn σ'' m'.dmem (reg c.m0 .r8) c.a.ps sp bytes pv
  r13 : reg m' .r13 = BitVec.ofNat 64 i
  r14 : reg m' .r14 = off ev.1 (24 * j)
  r15 : reg m' .r15 = (F192.ofE x).c0
  rbx : reg m' .rbx = (F192.ofE x).c1
  r12 : reg m' .r12 = (F192.ofE x).c2

end

/-- What the walk's state says. -/
theorem push_ok : (decide (wPush.S0.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (wPush.S0.reg .rbp = some (.var 18)) && writesWithin wPush.S0 [(0, 0, 8), (1, 256, 264), (2, 0, 24)] &&
    hasWord pushT wPush.S0 1 256 (.bin .add .W64 (.lit 24) (.var 29)) && hasWord pushT wPush.S0 2 0 (.var 24) && hasWord pushT wPush.S0 2 8 (.var 25) && hasWord pushT wPush.S0 2 16 (.var 26) &&
    decide (wPush.S0.reg .rcx = some (.ptr 1 0)) && decide (wPush.S0.reg .r13 = some (.var 21)) && decide (wPush.S0.reg .r14 = some (.bin .add .W64 (.lit 24) (.var 20))) && decide (wPush.S0.reg .rbx = some (.var 23)) &&
    decide (wPush.S0.reg .r15 = some (.var 30))) = true := by decide +kernel

/-- **The bytes of the value are written.** -/
public theorem push [Host] {c : TCall} {k i j : Nat} {σ' σ2 : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp : Sponge}
    {bytes : List UInt8} {pv pv2 : VecHdr} {m : MachineData} {s0 st : MachineState} {F : MachineState → Prop} (he : Entry c) (H : HomeC c) (hp : Placed tableCode k)
    (h : SendCut c i j σ' lines P d res cb ev sp bytes pv m) {x : E} (hxe : (evalsAt d i)[j]? = some x) (M : Mid c i j σ2 lines P res cb ev x (observed sp x) bytes pv2 m st.data) (hpc : st.pc = Host.addrOf (k + 5338))
    (hsi : reg st.data .rsi = BitVec.ofNat 64 (c.a.ps.proof ++ bytes).length) (hcap : (c.a.ps.proof ++ bytes).length + 24 ≤ pv2.cap.toNat) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ Next c k i j lines P d res cb ev st ∨ F st) st := by
  obtain ⟨hi, hj⟩ := h.lt
  have hF := h.finals
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hl⟩ := he.sizes le_rfl hdr
  have hL := (Entry.evals_len he hi hdr).2
  have hxj : x = (evalsAt d i)[j] := Option.some.inj (hxe.symm.trans (List.getElem?_eq_getElem hj))
  let ps := reg c.m0 .r8
  let len := (c.a.ps.proof ++ bytes).length
  have hk := M.kept
  have hT := M.tr
  -- The proof's block.
  have hb : (pv2.ptr, 1 * pv2.cap.toNat) ∈ pv2.block 1 := by
    unfold VecHdr.block
    split
    · rename_i h0
      rw [h0] at hcap
      exact absurd hcap (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : (0#64 : BitVec 64).toNat < 24) (Nat.le_add_left _ _)))
    · exact List.mem_singleton_self _
  have hbo : (pv2.ptr, 1 * pv2.cap.toNat) ∈ held c P res cb ev ++ pv2.block 1 := List.mem_append_right _ hb
  obtain ⟨bm, bw, -, b61, -, -⟩ := own_live hk hbo
  simp only [Nat.one_mul] at bm bw b61
  have hlen : len < 2 ^ 61 := by show (c.a.ps.proof ++ bytes).length < _; omega
  let dst := pv2.ptr + BitVec.ofNat 64 len
  have hdst : dst.toNat = pv2.ptr.toNat + len := toNat_add_ofNat _ _ (by unfold NoWrap at bw; show _ + (c.a.ps.proof ++ bytes).length < _; omega)
  have hdb : ∀ q, InRange dst 24 q → InRange pv2.ptr (1 * pv2.cap.toNat) q := fun q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by show (c.a.ps.proof ++ bytes).length + t < _; omega)
  have hps : (ps, psSize) ∈ ownWrites c := (psIn c).state
  have hpsw : NoWrap ps psSize := rw_wrap H hps
  let stp := off ev.1 (24 * (evalsAt d i).length)
  let N : BitVec 64 := BitVec.ofNat 64 c.a.n
  let vs : List (BitVec 64) := [ps, off ev.1 (24 * j), BitVec.ofNat 64 i, stp, N, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2, dst, pv2.ptr, BitVec.ofNat 64 len, P.tables]
  let env := pushT.envAt k (gh c vs) st.data
  have hrs : pushT.regions (gh c vs) = frameReg c.m0 :: [(ps, psSize), (dst, 24)] := rfl
  have hsn : ∀ r ∈ [(ps, psSize), (dst, 24)], Seen c.S c.m0 st.data.dmem r := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact rw_seen H hk hps (Nat.succ_pos _)
    · rw [List.mem_singleton.mp hr]
      exact (own_seen H hk hbo).part (o := len) (k := 24) (by simp only [Nat.one_mul]; exact hcap) (by decide)
  have hap : Apart ps psSize dst 24 := by
    have := rw_own H hk hps (Nat.succ_pos _) hbo
    unfold Apart at this ⊢
    simp only [Nat.one_mul] at this
    rw [hdst]
    omega
  have hsep : SepRo pushT.ro 1 [(ps, psSize), (dst, 24)] := ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩
  have hbp : reg st.data .rbp = rspOf c.m0 - 8#64 := M.stay.rbp.trans hF.body.rbp
  have w0 := hF.words0.stay M.stay
  have w1 := hF.words1.stay M.stay
  have wC := h.words.stay M.stay
  have evw := fun {o v : Nat} (ho : o ∈ [96, 160, 256, 576, 480, 192]) (hw : FW c m o v) ↦ M.stay.word (os := [96, 160, 256, 576, 480, 192]) (by decide) ho hw
  have hptr : ProverAsm.Runtime.WordAt st.data.dmem (ps + BitVec.ofNat 64 248) 8 pv2.ptr.toNat := by
    have := hT.2.2.1.1.2.1
    rwa [BitVec.add_assoc] at this
  have hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env)) pushT.words :=
    ⟨frame_in H hrs (.of w0.ps (congrArg BitVec.toNat (add_ofInt_zero ps))), .of hptr rfl, frame_in H hrs (.of (evw (by decide) h.stop) rfl), frame_in H hrs (.ofNat w0.n), frame_in H hrs (.of (evw (by decide) h.tables) rfl), trivial⟩
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval env) pushT.regs :=
    ⟨(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbp, hsi, M.r14, M.r13, M.r15, M.rbx, M.r12, trivial⟩
  have ok := push_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, u256⟩, u0⟩, u8⟩, u16⟩, qcx⟩, q13⟩, q14⟩, qbx⟩, q15⟩ := ok
  have hx := sent_next h.run hj
  rw [← hxj] at hx
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st5 : MachineState), lf.S = wPush.S0 → lf.Holds env k st5 →
      Finals c σ2 lines P d (evalBlocks res cb ev) (observed sp x) (bytes ++ x.toBytes) pv2 st5.data ∧ WordsC c res st5.data ∧ EvalsHeld c i d ev st5.data ∧ ClaimsTo st5.data.dmem res d cb ∧ FW c st5.data 480 P.tables.toNat ∧
        FW c st5.data 192 stp.toNat := by
    intro lf st5 hS hl5
    obtain ⟨lc, lS, lp⟩ := lf
    obtain rfl : lS = wPush.S0 := hS
    obtain ⟨k5, r5, f5, q5⟩ := leaf_put (f' := depth c.m0) H hk hbp hrs hsn hsep hl5 o1 (by omega) o2 (lim := [(1, 256, 264), (2, 0, 24)]) o3 fun p hm ↦ by
      rcases List.mem_cons.mp hm with rfl | hm
      · refine ⟨by decide, fun b n hb ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
        exact ⟨by decide, fun q hq ↦ .inl ⟨_, hps, hq⟩⟩
      · rw [List.mem_singleton.mp hm]
        refine ⟨by decide, fun b n hb ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (dst, 24) = some (b, n) from hb))
        exact ⟨le_rfl, fun q hq ↦ .inr ⟨_, hbo, hdb q hq⟩⟩
    have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ (ps.toNat + 256 ≤ q.toNat ∧ q.toNat < ps.toNat + 264) → ¬ InRange dst 24 q → st5.data.dmem.get? q = st.data.dmem.get? q := fun q hq h1 h2 ↦ q5 q hq fun p hm b n hb ↦ by
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
        exact h1
      · rw [List.mem_singleton.mp hm] at hb ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (dst, 24) = some (b, n) from hb))
        refine fun hx ↦ h2 ((inRange_iff ?_).mpr ?_)
        · unfold NoWrap at bw; show dst.toNat + 24 ≤ _; rw [hdst]; show _ + (c.a.ps.proof ++ bytes).length + 24 ≤ _; omega
        · simpa using hx
    have inps : ∀ q, ps.toNat + 256 ≤ q.toNat ∧ q.toNat < ps.toNat + 264 → InRange ps psSize q := fun q hq ↦ (inRange_iff hpsw).mpr (by have e : psSize = 288 := rfl; omega)
    have hnd := List.nodup_append.mp (own_nodup hk)
    have sblk : OwnSame (held c P res cb ev) st.data.dmem st5.data.dmem := fun b hb q hq ↦ same q (hk.own_stk H (List.mem_append_left _ hb) hq) (fun hx ↦ hk.own_rw H (List.mem_append_left _ hb) hq ⟨_, hps, inps q hx⟩)
      fun hx ↦ hnd.2.2 b hb _ ‹_› (own_eq hk (List.mem_append_left _ hb) hbo hq (hdb q hx))
    have s5 : StayW c [] [] (held c P res cb ev) st.data st5.data := ⟨r5, f5, sblk, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩
    have s : StayW c [] lim (held c P res cb ev) m st5.data := M.stay.trans s5 fun _ h ↦ h
    have hreg1 : (pushT.regions (gh c vs))[1]? = some (ps, psSize) := rfl
    have hreg2 : (pushT.regions (gh c vs))[2]? = some (dst, 24) := rfl
    have z0 : dst + BitVec.ofNat 64 0 = dst := BitVec.add_zero _
    have hlw : ProverAsm.Runtime.WordAt st5.data.dmem (ps + BitVec.ofNat 64 256) 8 (len + 24) := by
      have := leaf_word hl5.1 u256 hreg1
      have e : ((Sym.bin .add .W64 (.lit 24) (.var 29)).eval env).toNat = len + 24 := by
        show (BinOp.add.apply .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 len)).toNat = _
        rw [add64, ← BitVec.ofNat_add, ofNat_word (by omega), Nat.add_comm]
      change ProverAsm.Runtime.WordAt _ _ 8 ((Sym.bin .add .W64 (.lit 24) (.var 29)).eval env).toNat at this
      rwa [e] at this
    have hxb : BytesAt st5.data.dmem dst x.toBytes := limbs_at (by have := leaf_word hl5.1 u0 hreg2; rw [z0] at this; exact this) (leaf_word hl5.1 u8 hreg2) (leaf_word hl5.1 u16 hreg2)
    have hrwb : ∀ r ∈ ownWrites c, ∀ q, InRange r.1 r.2 q → ¬ scratchRet c.m0 c.S q ∧ ¬ InRange dst 24 q := fun r hr q hq ↦
      ⟨fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hr, hq⟩), fun hx ↦ hk.own_rw H hbo (hdb q hx) ⟨r, hr, hq⟩⟩
    have hpsq : ∀ {a n : Nat}, a + n ≤ 288 → (a + n ≤ 256 ∨ 264 ≤ a) → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → st5.data.dmem.get? q = st.data.dmem.get? q := fun {a n} h1 h2 q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have e : psSize = 288 := rfl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨a1, a2⟩ := hrwb _ hps (ps + BitVec.ofNat 64 (a + t)) (inRange_lt' (by show _ < psSize; omega))
      refine same _ a1 (fun hx ↦ ?_) a2
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at hpsw; omega)] at hx
      omega
    have hod := (open_facts hk hT).1
    have tr5 : TranscriptIn σ2 st5.data.dmem ps c.a.ps (observed sp x) (bytes ++ x.toBytes) pv2 := by
      refine proof_put hT hcap hlw hxb (fun q hq ↦ ?_) (fun t ht ↦ ?_) ?_
      · rcases hq with hq | hq | ⟨b, hb, hq⟩
        · exact hpsq (a := 0) (n := 256) (by decide) (.inl (by decide)) q (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hq)
        · exact hpsq (by decide) (.inr (by decide)) q hq
        · obtain ⟨a1, a2⟩ := hrwb _ ((psIn c).opens b hb) q hq
          exact same q a1 (fun hx ↦ not_both_of_apart ((List.pairwise_cons.mp hod.2).1 b hb) hpsw (hod.1 b (List.mem_cons_of_mem _ hb)) (inps q hx) hq) a2
      · have hin : InRange pv2.ptr (1 * pv2.cap.toNat) (pv2.ptr + BitVec.ofNat 64 t) := inRange_lt' (by omega)
        refine same _ (hk.own_stk H hbo hin) (fun hx ↦ hk.own_rw H hbo hin ⟨_, hps, inps _ hx⟩) fun hx ↦ ?_
        rw [inRange_iff (by unfold NoWrap at bw; show dst.toNat + 24 ≤ _; rw [hdst]; show _ + (c.a.ps.proof ++ bytes).length + 24 ≤ _; omega), hdst, toNat_add_ofNat _ _ (by unfold NoWrap at bw; omega)] at hx
        have : len ≤ t := by omega
        exact absurd ht (Nat.not_lt_of_le this)
      · have := (own_live k5 hbo).1
        simpa only [Nat.one_mul] using this
    have hB : Body c σ2 lines (P.blocks c.a.n ++ evalBlocks res cb ev) (observed sp x) (bytes ++ x.toBytes) pv2 st5.data := ⟨r5.trans hbp, (kept_body H).mpr k5, tr5.1, tr5.2⟩
    have hPb : ∀ b ∈ P.blocks c.a.n, b ∈ held c P res cb ev := fun _ hb ↦ List.mem_append_left _ hb
    have hcl : ∀ b ∈ claimBlocks res cb, b ∈ held c P res cb ev := fun _ hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
    have evs := fun {o v : Nat} (ho : o ∈ [96, 160, 256, 576, 480, 192]) (hw : FW c m o v) ↦ s.word (os := [96, 160, 256, 576, 480, 192]) (by decide) ho hw
    refine ⟨⟨hB, hF.words0.stay s, hF.words1.stay s, tables_stay hF.tables h6.le s fun b hb ↦ hPb b (List.mem_append_left _ hb), chi_stay hF.chi hl.le s hPb⟩, h.words.stay s,
      ⟨⟨evs (by decide) h.evals.buf.1, evs (by decide) h.evals.buf.2⟩, ⟨evs (by decide) h.evals.len.1, h.evals.len.2⟩, evs (by decide) h.evals.tau,
        es_keep h.evals.vals (s.blocks.same (b := (ev.1, 24 * ev.2)) (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))) (Nat.mul_le_mul_left _ h.evals.len.2)), h.evals.align⟩,
      claims_keep h.claims (fun t ht q hq ↦ ?_) fun b hb ↦ s.blocks.same (hcl b (.tail _ hb)) le_rfl, evs (by decide) h.tables, evs (by decide) h.stop⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e48 : claimsBytes = 48 := rfl
    have hc := h.count
    rw [e48] at hq ⊢
    exact s.blocks _ (hcl _ (.head _)) _ (inRange_lt' (by show 48 * t + q < 6 * 48; omega))
  -- The test.
  have hnx : off ev.1 (24 * j) + BitVec.ofNat 64 24 = off ev.1 (24 * (j + 1)) := by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have h14 : (Sym.bin .add .W64 (.lit 24) (.var 20)).eval env = off ev.1 (24 * (j + 1)) := by
    refine Eq.trans ?_ hnx
    show BinOp.add.apply .W64 (BitVec.ofNat 64 24) (off ev.1 (24 * j)) = _
    rw [add64, BitVec.add_comm]
  have test : CmpOp.eq.apply .W64 ((Sym.bin .add .W64 (.lit 24) (.var 20)).eval env) stp = decide (j + 1 = (evalsAt d i).length) := by
    rw [h14, eq64, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]⟩
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hx)
    rw [ofNat_word (by omega), ofNat_word (by omega)] at this
    omega
  refine tmpl_walk H hk hp wPush hrs hsn hsep hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun _ h ↦ by cases h) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st5 hl5 _ ↦ .done _ (.inl (.inl ⟨hl5.2.2, σ2, observed sp x, bytes ++ x.toBytes, pv2, ?_⟩)), fun st5 hl5 _ ↦ .done _ (.inl (.inr ⟨hl5.2.2, σ2, observed sp x, bytes ++ x.toBytes, pv2, ?_⟩)), trivial⟩
  · rw [List.mem_singleton.mp hq]
    exact (add64 _ _).trans (add_ofInt_zero _).symm
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key _ _ rfl hl5
    have hc := hl5.2.1.1
    change (!CmpOp.eq.apply .W64 ((Sym.bin .add .W64 (.lit 24) (.var 20)).eval env) stp) = true at hc
    rw [test] at hc
    have hne : j + 1 ≠ (evalsAt d i).length := by simpa using hc
    exact ⟨⟨hi, by omega⟩, h.count, hx, a1, a2, a3, a5, a6, tmpl_reg hl5 q13, (tmpl_reg hl5 q14).trans h14, (tmpl_reg hl5 qcx).trans (add_ofInt_zero _), a4⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key _ _ rfl hl5
    have hc := hl5.2.1.1
    change (!CmpOp.eq.apply .W64 ((Sym.bin .add .W64 (.lit 24) (.var 20)).eval env) stp) = false at hc
    rw [test] at hc
    have hne : j + 1 = (evalsAt d i).length := by simpa using hc
    rw [hne] at hx
    exact ⟨hi, h.count, sent_last hx (by omega), a1, a2, a3, tmpl_reg hl5 q13, tmpl_reg hl5 q15, tmpl_reg hl5 qbx, a4⟩

#guard_axioms push

end ProverAsm.Bus.X64.Table.Prove.Send
