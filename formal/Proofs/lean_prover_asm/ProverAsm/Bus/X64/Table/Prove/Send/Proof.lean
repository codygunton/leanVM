module

public import ProverAsm.Bus.X64.Table.Prove.Send.Store
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Send.Walks
import all ProverAsm.Bus.X64.Table.Prove.Send.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Transcript.X64Tier.Common
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Heavy

/-!
# The loop that sends a table's values (5302 to 5392)

- `step`: one iteration. With four scalars waiting, `duplex` comes first.
- `send`: from the values in their buffer to all of them sent, or a growth of the proof was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr psSize duplexStack DuplexSpec)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- **An element of a list in memory**, as the words of its limbs. -/
public theorem es_at {d : DataMem} {p : BitVec 64} {xs : List E} (h : Statement.Bus.EsAt d p xs) {j : Nat} {x : E} (hx : xs[j]? = some x) : ProverX64V3Clmul.Mle.EqEval.EAt d (off p (24 * j)) x := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hw := h.1
  have hw' : NoWrap (off p (24 * j)) 24 := by
    unfold NoWrap at hw ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ProverX64V3Clmul.Mle.MleEval.eAt_of_bytes hw' fun i hi ↦ ?_
  have hi' : i < 24 := hi
  have e : xs.flatMap E.toBytes = (xs.take j).flatMap E.toBytes ++ (xs[j].toBytes ++ (xs.drop (j + 1)).flatMap E.toBytes) := by
    rw [← List.flatMap_cons, ← List.flatMap_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hl : ((xs.take j).flatMap E.toBytes).length = 24 * j := by rw [es_len, List.length_take, Nat.min_eq_left hj.le]
  have hb := h.2 (24 * j + i) (by rw [es_len]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hb]
  refine congrArg some ?_
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp only [hl, Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

/-- **One iteration**: value `j` is sent. -/
theorem step [Host] {c : TCall} {k i j Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp : Sponge}
    {bytes : List UInt8} {pv : VecHdr} {s0 st : MachineState} (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hres : ReserveFull AllocAbort c.rt Sr) (hD : DuplexSpec) (hSr : Sr + 3840 + 112 ≤ c.S)
    (hSd : duplexStack + 3840 + 112 ≤ c.S) (h : SendCut c i j σ' lines P d res cb ev sp bytes pv st.data) (hpc : st.pc = Host.addrOf (k + 5307)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ Next c k i j lines P d res cb ev st ∨ TableRefused k s0 st) st := by
  have hF := h.finals
  have hk : KeptC c (depth c.m0) σ' lines (held c P res cb ev ++ pv.block 1) st.data := hF.body.keptC H
  have hT : TranscriptIn σ' st.data.dmem (reg c.m0 .r8) c.a.ps sp bytes pv := ⟨hF.body.ground, hF.body.ps⟩
  obtain ⟨hi, hj⟩ := h.lt
  obtain ⟨x, hxe⟩ : ∃ x, (evalsAt d i)[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
  let ps := reg c.m0 .r8
  let src := off ev.1 (24 * j)
  have hps : (ps, psSize) ∈ ownWrites c := (psIn c).state
  have hseen := rw_seen H hk hps (Nat.succ_pos _)
  have hevb : (ev.1, 24 * ev.2) ∈ held c P res cb ev ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hcap := h.evals.len.2
  obtain ⟨-, evw, -, -, -, -⟩ := own_live hk hevb
  have hsrc : src.toNat = ev.1.toNat + 24 * j := toNat_add_ofNat _ _ (by unfold NoWrap at evw; simp only at evw; omega)
  have hap : Apart ps psSize src 24 := by
    have := rw_own H hk hps (Nat.succ_pos _) hevb
    unfold Apart at this ⊢
    simp only at this
    rw [hsrc]
    omega
  obtain ⟨l0, l1, l2⟩ := es_at h.evals.vals hxe
  obtain ⟨f1, f0⟩ := fs_words hT.2.1 hseen.map hT.1
  have h4 := ProverAsm.Transcript.X64Tier.FsAt.count_le hT.2.1
  let vs : List (BitVec 64) := [ps, src, BitVec.ofNat 64 i, BitVec.ofNat 64 sp.pending.length, 0, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2]
  have hrs : sendT.regions (gh c vs) = frameReg c.m0 :: [(ps, psSize), (src, 24)] := rfl
  have test : CmpOp.eq.apply .W64 (BitVec.ofNat 64 sp.pending.length) (BitVec.ofNat 64 4) = decide (sp.pending.length = 4) := by
    rw [eq64, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun hx ↦ by have := congrArg BitVec.toNat hx; rwa [ofNat_word (by omega)] at this, fun hx ↦ by rw [hx]⟩
  have hpv : ∀ b ∈ pv.block 1, b ∈ held c P res cb ev ++ pv.block 1 ∧ b ∈ held c P res cb ev ++ pv.block 1 := fun b hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩
  refine table_walk H hk hF.body.rbp hp wSend hrs ⟨hseen, (own_seen H hk hevb).part (o := 24 * j) (k := 24) (by simp only; omega) (by decide), trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ hpc rfl
    ⟨h.r14.trans (add_ofInt_zero _).symm, h.rcx.trans (add_ofInt_zero _).symm, h.r13, trivial⟩
    ⟨frame_in H hrs (.of hF.words0.ps (congrArg BitVec.toNat (add_ofInt_zero ps))), .of f0 rfl, .ofNat f1, .of (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact l0) rfl, .of l1 rfl, .of l2 rfl, trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ hr
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [(384, 392)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  -- There is room in the sponge.
  · have hn : sp.pending.length ≠ 4 := by
      have hc := hl1.2.1.1
      change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 sp.pending.length) (BitVec.ofNat 64 4)) = true at hc
      rw [test] at hc
      simpa using hc
    have rg := fun {q v} (hx : wSend.S0.reg q = some v) ↦ tmpl_reg hl1 hx
    exact store he H hp hres hSr h hxe ⟨k1, (s1.weak.sub fun _ hb ↦ List.mem_append_left _ hb).more (fun _ hr ↦ absurd hr List.not_mem_nil), s1.transcript he H hT k1 hpv, rg (v := .var 21) (by decide +kernel),
      (rg (v := .ptr 2 0) (by decide +kernel)).trans (add_ofInt_zero _), rg (v := .var 24) (by decide +kernel), rg (v := .var 25) (by decide +kernel), rg (v := .var 26) (by decide +kernel)⟩ rfl (by omega) rfl hl1.2.2
      (rg (v := .var 22) (by decide +kernel)) r1
  -- Four scalars wait.
  have hn : sp.pending.length = 4 := by
    have hc := hl1.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 sp.pending.length) (BitVec.ofNat 64 4)) = false at hc
    rw [test] at hc
    simpa using hc
  have rg := fun {q v} (hx : wSend.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  have w384 : FW c st1.data 384 (F192.ofE x).c1.toNat := tmpl_word H hrs hl1 (o := 384) (v := .var 25) (by decide +kernel)
  refine duplex_step (l1 := held c P res cb ev) (l2 := []) (o := 704) H hD hSd (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_right _ hr)) he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 (psIn c)
    (by rw [List.append_nil]; exact k1) hl1.2.2.1 ((rg (v := .ptr 0 712) (by decide +kernel)).trans (frame_ptr H hrs 704)) (by decide) ((rg (v := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _))
    (s1.transcript he H hT k1 hpv) r1 fun st2 k2 a2 _ t2 ↦ ?_
  rw [List.append_nil] at k2 a2
  have s2 : StayW c [] [(704, 728)] (held c P res cb ev ++ pv.block 1) st1.data st2.data := .after a2
  have s12 := s1.weak.trans s2 fun _ h ↦ h
  let vs2 : List (BitVec 64) := [ps, src, BitVec.ofNat 64 i, 0, 0, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2]
  have hrs2 : backT.regions (gh c vs2) = frameReg c.m0 :: [(ps, psSize)] := rfl
  have hseen2 := rw_seen H k2 hps (Nat.succ_pos _)
  refine table_walk H k2 (s12.rbp.trans hF.body.rbp) hp wBack hrs2 ⟨hseen2, trivial⟩ ⟨trivial, trivial⟩ (a2.pc.trans hl1.2.2.2) rfl
    ⟨(a2.regs .rbx rfl).trans (rg (v := .ptr 1 0) (by decide +kernel)), (a2.regs .r14 rfl).trans ((rg (v := .ptr 2 0) (by decide +kernel)).trans (add_ofInt_zero _)), (a2.regs .r13 rfl).trans (rg (v := .var 21) (by decide +kernel)),
      (a2.regs .r15 rfl).trans (rg (v := .var 24) (by decide +kernel)), (a2.regs .r12 rfl).trans (rg (v := .var 26) (by decide +kernel)), trivial⟩
    ⟨frame_in H hrs2 (.of (s2.word (os := [384]) (by decide) (by decide) w384) rfl), .ofNat (fs_words t2.2.1 hseen2.map t2.1).1, trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ a2.reach
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  have rg3 := fun {q v} (hx : wBack.S0.reg q = some v) ↦ tmpl_reg hl3 hx
  exact store (n := 0) he H hp hres hSr h hxe ⟨k3, (s12.trans s3.weak fun _ h ↦ h).sub fun _ hb ↦ List.mem_append_left _ hb, s3.transcript he H t2 k3 hpv, rg3 (v := .var 21) (by decide +kernel),
    rg3 (v := .var 20) (by decide +kernel), rg3 (v := .var 24) (by decide +kernel), rg3 (v := .var 25) (by decide +kernel), rg3 (v := .var 26) (by decide +kernel)⟩ (ProverAsm.Transcript.X64Tier.observed_duplexed hn x) (by decide) rfl
    hl3.2.2 (rg3 (v := .lit 0) (by decide +kernel)) r3

/-- **The loop** from value `j` on. -/
theorem loop [Host] {c : TCall} {k i Sr : Nat} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {s0 : MachineState} (he : Entry c) (H : HomeC c)
    (hp : Placed tableCode k) (hres : ReserveFull AllocAbort c.rt Sr) (hD : DuplexSpec) (hSr : Sr + 3840 + 112 ≤ c.S) (hSd : duplexStack + 3840 + 112 ≤ c.S) : ∀ (n j : Nat) {σ' : RtState} {sp : Sponge} {bytes : List UInt8}
    {pv : VecHdr} {st : MachineState}, (evalsAt d i).length - j = n → SendCut c i j σ' lines P d res cb ev sp bytes pv st.data → st.pc = Host.addrOf (k + 5307) → Reaches s0 st →
      Eventually (step1 Host.exe) (fun st ↦ At k 5392 (fun m ↦ ∃ σ'' sp bytes pv, SentCut c i σ'' lines P d res cb ev sp bytes pv m) st ∨ TableRefused k s0 st) st
  | 0, j, _, _, _, _, _, hn, h, _, _ => absurd h.lt.2 (by omega)
  | n + 1, j, _, _, _, _, _, hn, h, hpc, hr =>
    (eventually_reaches (step he H hp hres hD hSr hSd h hpc hr)).bind fun st' ⟨hq, hr'⟩ ↦ by
      rcases hq with (⟨hpc', _, _, _, _, h'⟩ | hq) | hq
      · exact loop he H hp hres hD hSr hSd n (j + 1) (by omega) h' hpc' (hr.trans hr')
      · exact .done _ (.inl hq)
      · exact .done _ (.inr hq)

/-- **The values of a table are sent.** -/
public theorem send [Host] {c : TCall} {k i Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp : Sponge}
    {bytes : List UInt8} {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hres : ReserveFull AllocAbort c.rt Sr) (hD : DuplexSpec) (hSr : Sr + 3840 + 112 ≤ c.S) (hSd : duplexStack + 3840 + 112 ≤ c.S) :
    Stretch k 5302 (EvalsCut c i σ' lines P d res cb ev sp bytes pv) (At k 5392 fun m ↦ ∃ σ'' sp bytes pv, SentCut c i σ'' lines P d res cb ev sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hF := h.finals
  have hk := hF.body.keptC H
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hl⟩ := he.sizes le_rfl hdr
  let vs : List (BitVec 64) := [ev.1, BitVec.ofNat 64 (24 * (evalsAt d i).length), reg c.m0 .r8, BitVec.ofNat 64 i]
  have hrs : evalsT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk hF.body.rbp hp wEvals hrs trivial trivial rfl rfl ⟨h.r14, h.r12, h.r13, trivial⟩ ⟨frame_in H hrs (.of hF.words0.ps rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(192, 200)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  have rg := fun {q v} (hx : wEvals.S0.reg q = some v) ↦ tmpl_reg hl1 hx
  have hpv : ∀ b ∈ pv.block 1, b ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 := fun _ hb ↦ List.mem_append_right _ hb
  have hcl : ∀ b ∈ claimBlocks res cb, b ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 := fun _ hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))
  have evs := fun {o v : Nat} (ho : o ∈ [96, 160, 256, 576, 480]) (hw : FW c m o v) ↦ s1.word (os := [96, 160, 256, 576, 480]) (by decide) ho hw
  refine loop he H hp hres hD hSr hSd _ 0 rfl ⟨⟨h.lt, (Entry.evals_len he h.lt hdr).1⟩, h.count, h.run, hF.stay (hF.body.stay he H s1 k1 hpv) s1 h6.le hl.le fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb), h.words.stay s1,
    ⟨⟨evs (by decide) h.evals.buf.1, evs (by decide) h.evals.buf.2⟩, ⟨evs (by decide) h.evals.len.1, h.evals.len.2⟩, evs (by decide) h.evals.tau,
      es_keep h.evals.vals (s1.blocks.same (b := (ev.1, 24 * ev.2)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))) (Nat.mul_le_mul_left _ h.evals.len.2)), h.evals.align⟩,
    evs (by decide) h.tables, ?_, rg (v := .var 22) (by decide +kernel), (rg (v := .var 19) (by decide +kernel)).trans (BitVec.add_zero _).symm, rg (v := .var 21) (by decide +kernel),
    claims_keep h.claims (fun t ht q hq ↦ ?_) fun b hb ↦ s1.blocks.same (hcl b (.tail _ hb)) le_rfl⟩ hl1.2.2 r1
  · have := tmpl_word H hrs hl1 (o := 192) (v := .bin .add .W64 (.var 19) (.var 20)) (by decide +kernel)
    exact (congrArg (fun x : BitVec 64 ↦ ProverAsm.Runtime.WordAt st1.data.dmem (gf c.m0 192) 8 x.toNat) (add64 ev.1 (BitVec.ofNat 64 (24 * (evalsAt d i).length)))).mp this
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e48 : claimsBytes = 48 := rfl
    have hc := h.count
    have hi := h.lt
    rw [e48] at hq ⊢
    exact s1.blocks _ (hcl _ (.head _)) _ (inRange_lt' (by show 48 * t + q < 6 * 48; omega))

#guard_axioms send

end ProverAsm.Bus.X64.Table.Prove.Send
