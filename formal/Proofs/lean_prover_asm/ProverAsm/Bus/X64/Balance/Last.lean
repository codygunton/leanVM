module

public import ProverAsm.Bus.X64.Balance.Site
public import ProverAsm.Bus.X64.BalanceCallees.SendHole
public import ProverAsm.Transcript.X64Tier.ObserveSite.Spec
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Callees
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# The last scalar of `leaf::prove_balance` (x86-64)

`last_send`: from the end of the share's loop (directive 5907, `AtFolded`) to the return of the last `send` (directive 5925, `AtSent`), or a refused allocation. The transcript is then the specification's (`busAt` at `3`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance
open ProverAsm.Contract.Bus.AddScalarSite (balanceSite SitePre)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt TasksItAt)
open ProverAsm.Contract.Bus.Callees (LeafBlockAt SlotsAt)
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count sideBlks sideLay sideBeta forms0 sidesRun)
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim dot)

@[expose] public section

/-- **The last scalar is sent** (directive 5925): the transcript is the specification's at the bus's end. R13 is the weights' buffer, its capacity at `32`; the slots' buffer is at `56`, its capacity in R14. -/
structure AtSent [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (wb sb : BitVec 64) (pv : VecHdr) (s : BusState)
    (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (psBlocks c pv ++ (F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims ++ [(wb, 24), (sb, 24)])) 0 m
  sent : Sent c pv sp bytes σ' m
  walked : transcriptRun (busAt c.a.L c.a.colsA 3) c.a.ps.sponge = some (s, sp, bytes)
  words0 : Words0 c F m
  wPtr : FW c m 592 F.w.toNat
  cwPtr : FW c m 240 F.cw.toNat
  point : PointOk c z s.point m
  claims : ClaimsAt m.dmem (bf c.m0 248) Cs (busProofOf c.a s).claims
  forms : ∀ l < 3, FormsAt m.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) (sideForms c.a s l)
  r13 : reg m .r13 = wb
  r14 : (reg m .r14).toNat = 1
  weightsCap : FW c m 32 1
  slots : FW c m 56 sb.toNat

end

public section

section
variable {bs : List (BitVec 64 × Nat)}

/-- The claims go over a step that leaves their blocks, if the header is at `p'` then. -/
theorem ClaimsAt.moved {d d' : DataMem} {p p' : BitVec 64} {B : ClaimBufs} {cs : List ColumnClaim} (h : ClaimsAt d p B cs) (he : VecOf d' p' B.buf cs.length) (ho : OwnSame bs d d') (hb : ∀ b ∈ B.blocks cs, b ∈ bs) : ClaimsAt d' p' B cs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨he, h2, fun i hi ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := h3 i hi
  have hbuf : Held bs B.buf.1 (56 * B.buf.2) := held_vb (fun b hx ↦ hb b (List.mem_append_left _ hx)) le_rfl
  have hle : 56 * i + 56 ≤ 56 * B.buf.2 := by have := h1.le; omega
  have hq := (Eqs.ofOwn ho hbuf).sub (o := 56 * i) (k := 56) hle
  have hp : Held bs (B.points i) (24 * cs[i].point.length) := held_vb (b := (B.points i, cs[i].point.length)) (fun b hx ↦ hb b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by
    rw [List.getD_eq_getElem _ _ hi]; exact hx⟩))) le_rfl
  refine ⟨g1.keep (hq.mono (by omega)), (Eqs.ofOwn ho hp).es g2, (hq.sub (o := 24) (k := 8) (by omega)).usize g3, (hq.sub (o := 32) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) g4⟩

theorem ClaimsAt.keep {d d' : DataMem} {p : BitVec 64} {B : ClaimBufs} {cs : List ColumnClaim} (h : ClaimsAt d p B cs) (he : Eqs d d' p 24) (ho : OwnSame bs d d') (hb : ∀ b ∈ B.blocks cs, b ∈ bs) : ClaimsAt d' p B cs :=
  h.moved (h.1.keep he) ho hb

/-- The forms too. -/
theorem FormsAt.moved {d d' : DataMem} {p p' : BitVec 64} {B : FormBufs} {fs : Array BusForm} (h : FormsAt d p B fs) (he : VecOf d' p' (B.buf, 6) 6) (ho : OwnSame bs d d') (hb : ∀ b ∈ B.blocks, b ∈ bs) : FormsAt d' p' B fs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨he, h2, h3, fun t ht ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h4 t ht
  have hbuf : Held bs B.buf 432 := .inr ⟨_, hb _ List.mem_cons_self, rfl, le_rfl⟩
  have hq := (Eqs.ofOwn ho hbuf).sub (o := 72 * t) (k := 72) (by omega)
  have hin : ∀ b ∈ vb 24 (B.coeffs t) ++ vb 40 (B.prods t), b ∈ bs := fun b hx ↦ hb b (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), hx⟩))
  have hc : Held bs (B.coeffs t).1 (24 * fs[t].coeffs.toList.length) := held_vb (fun b hx ↦ hin b (List.mem_append_left _ hx)) (by rw [Array.length_toList]; exact g1.le)
  have hp : Held bs (B.prods t).1 (40 * fs[t].prods.length) := held_vb (fun b hx ↦ hin b (List.mem_append_right _ hx)) g3.le
  have hpe := Eqs.ofOwn ho hp
  refine ⟨g1.keep (hq.mono (by omega)), (Eqs.ofOwn ho hc).es g2, g3.keep (hq.sub (o := 24) (k := 24) (by omega)), ⟨g4.1, fun i hi ↦ ?_⟩, (hq.sub (o := 48) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) g5⟩
  obtain ⟨f1, f2, f3⟩ := g4.2 i hi
  exact ⟨(hpe.sub (o := 40 * i) (k := 8) (by omega)).usize f1, (hpe.sub (o := 40 * i + 8) (k := 8) (by omega)).usize f2, (hpe.sub (o := 40 * i + 16) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) f3⟩

theorem FormsAt.keep {d d' : DataMem} {p : BitVec 64} {B : FormBufs} {fs : Array BusForm} (h : FormsAt d p B fs) (he : Eqs d d' p 24) (ho : OwnSame bs d d') (hb : ∀ b ∈ B.blocks, b ∈ bs) : FormsAt d' p B fs :=
  h.moved (h.1.keep he) ho hb

end

/-! ## The stretch -/

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {wb sb : BitVec 64} {pv : VecHdr} {s : BusState} {ws ss : Array E} {sp : Sponge} {bytes : List UInt8}
  {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState}

set_option quotPrecheck false in
/-- The blocks that are held beside the `ProverState`'s. -/
local notation "rest" => F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims ++ [(wb, 24), (sb, 24)]

omit [Host] in
/-- **The two writes of the spilled scalar** and the observed sponge are the body's own. -/
theorem wr_mine [Kraken.Labels] (hE : AtEntry c) (hS : 2464 ≤ c.S) {m : MachineData} {q : BitVec 64} (hrsp : rspOf m = rspOf c.m0 - 2456#64)
    (hq : ProverAsm.Transcript.X64Tier.ObserveSite.Wr balanceSite (c.S - 2456) (balancePs c.m0) m q) :
    InRange (balancePs c.m0) 240 q ∨ ((scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q) ∧ (q.toNat < (rspOf c.m0).toNat - 2456 ∨ (rspOf c.m0).toNat - 2456 + 272 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456 + 296)) := by
  have H := hE.home
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf c.m0).toNat - 2456 := by rw [hrsp]; exact H.sub (n := 2456) (by omega)
  have out : ∀ q : BitVec 64, (rspOf c.m0).toNat - c.S ≤ q.toNat → q.toNat < (rspOf c.m0).toNat - 2456 + 296 → scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := fun q h3 h4 ↦
    ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  rcases hq with hq | ⟨h3, h4⟩ | ⟨w, hw, h3, h4⟩
  · exact .inl hq
  · rw [h2] at h3 h4
    exact .inr ⟨out q (by omega) (by omega), .inl h4⟩
  · obtain rfl : w = (272, 24) := List.mem_singleton.mp hw
    rw [h2] at h3 h4
    exact .inr ⟨out q (by omega) (by omega), .inr ⟨by omega, by omega⟩⟩

/-- **From the end of the share's loop to the return of the last `send`** (directives 5907 to 5925). `s0` is the entry of `prove_balance`, `k` its code's place. `hl`: no proof is so long. -/
theorem last_send {S0 Sw : Nat} {offS : Nat} {s0 : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c)
    (h : AtFolded c F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data) (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61) (hpc : st.pc = Host.addrOf (k + 5909)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5925) ∧ ∃ pv' sp' bytes' σ'', AtSent c F z Fs Cs wb sb pv' s sp' bytes' σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have H := hE.home
  have hw1 : ws.size = 1 := h.share.size.1
  have hs1 : ss.size = 1 := h.share.size.2
  have hb0 := h.share.body
  rw [hw1, hs1] at hb0
  have hb : Body c σ' lines (psBlocks c pv ++ rest) 0 st.data := by simpa only [List.append_assoc, Nat.mul_one] using hb0
  have hk := hb.call
  have hsbo : (sb, 24) ∈ psBlocks c pv ++ rest := List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hsl := own_live hk hsbo
  have hse := own_seen H hE.args hk hsbo le_rfl (by show 0 < 24; decide)
  have hrsp : rspOf st.data = rspOf c.m0 - 2456#64 := hk.rsp
  have sl : ∀ i, frameAt st.data i = bf c.m0 i := fun i ↦ by show rspOf st.data + _ = _; rw [hrsp]; rfl
  have hsite := hb.site hE h.share.sent (by omega) balanceSite rfl rfl
  have hx : ss.toList = [ss.getD 0 0] := by
    obtain ⟨l⟩ := ss
    match l, hs1 with
    | [x], _ => rfl
  have hpre : SitePre c.rt (c.S - 2456) σ' sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv } (ss.getD 0 0) sb (balancePs c.m0) st.data := by
    refine ⟨hsite, by rw [sl]; exact h.slots, ?_, hsl.2.1, ?_⟩
    · have := h.share.slots.2
      rw [hx] at this
      simpa using this
    · refine Fragment.apart_of_disjoint (by show 0 < c.S - 2456 + 2528; omega) (by decide) (hsite.apart.1 _ List.mem_cons_self) hsl.2.1 fun q hq hq' ↦ ?_
      have h2 := H.sub (n := 2456) (by omega)
      have h3 := H.sub (n := c.S) le_rfl
      have h1 := H.rsp
      have hw := hE.args.wrap
      have e : rspOf st.data - BitVec.ofNat 64 (c.S - 2456) = rspOf c.m0 - BitVec.ofNat 64 c.S := by
        apply BitVec.eq_of_toNat_eq
        rw [h3, hrsp, sub_nat _ _ (by rw [show rspOf c.m0 - 2456#64 = rspOf c.m0 - BitVec.ofNat 64 2456 from rfl, h2]; omega), show rspOf c.m0 - 2456#64 = rspOf c.m0 - BitVec.ofNat 64 2456 from rfl, h2]
        omega
      rw [e] at hq
      obtain ⟨i, hi, rfl⟩ := exists_off hq
      have hi : i < c.S - 2456 + 2528 := hi
      have h4 : (rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - c.S + i := by rw [toNat_add_ofNat _ _ (by omega), h3]
      by_cases hc : i < c.S + 8
      · exact hse.stack _ hq' (H.stkR.mpr (by omega))
      · refine hse.args (i - c.S - 8) (by omega) ?_
        have h8 : (off (rspOf c.m0) 8).toNat = (rspOf c.m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
        have e : rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i = off (off (rspOf c.m0) 8) (i - c.S - 8) := BitVec.eq_of_toNat_eq (by rw [h4, off, toNat_add_ofNat _ _ (by omega), h8]; omega)
        rwa [← e]
  -- The callees.
  have tr : ∀ {b : Nat} {l : String} {F : List Directive}, ProverAsm.Statement.X64.transcriptFns[b]? = some (l, F) → ∃ k, Placed F k := fun hb ↦
    hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 12) rfl, List.mem_of_getElem? hb⟩)
  have rf : ∀ {b : Nat} {l : String} {F : List Directive}, ProverAsm.Statement.X64.runtimeFns[b]? = some (l, F) → ∃ k, Placed F k := fun hb ↦
    hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 10) rfl, List.mem_of_getElem? hb⟩)
  obtain ⟨kd, hkd⟩ := tr (b := 2) (l := _) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  obtain ⟨ko, hko⟩ := tr (b := 3) (l := _) (F := ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code) rfl
  obtain ⟨ks, hks⟩ := tr (b := 10) (l := _) (F := ProverX64V3Clmul.Transcript.ProverStateSend.code) rfl
  obtain ⟨kf, hkf⟩ := rf (b := 14) (l := _) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl
  obtain ⟨kr, hkr⟩ := rf (b := 48) (l := _) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  have hob := ProverAsm.Transcript.X64Tier.ObserveSite.observe_step hp (ProverAsm.Transcript.X64Tier.Callees.observe_spec_placed hko hkd) (by show 344 + 16 ≤ c.S - 2456; omega) hpre
  have hst : st = ⟨st.data, Host.addrOf (k + 5909)⟩ := by rw [← hpc]
  rw [← hst] at hob
  refine (eventually_reaches hob).bind fun st1 ⟨⟨hpc1, hd1⟩, hr1⟩ ↦ ?_
  refine (eventually_reaches (ProverAsm.Transcript.X64Tier.ObserveSite.send_call hp (by omega) hpre hpc1 hd1)).bind fun st2 ⟨⟨hpc2, hret, hc, hsp, hkeep⟩, hr2⟩ ↦ ?_
  have hrun := ProverAsm.Bus.X64.BalanceCallees.Send.send_ends hks hkr hkf hmal hre (S := c.S - 2456 - 8) (by omega) _ _ _ _ _ _ hl _ hsp
  have hst2 : st2 = ⟨st2.data, Kraken.label! sendLabel⟩ := by rw [← hpc2]
  rw [← hst2] at hrun
  refine (eventually_reaches hrun).mono fun st3 ⟨hx3, hr3⟩ ↦ ?_
  rcases hx3 with ⟨hpc3, hsp3, hpost, hhole⟩ | hx3
  swap
  · exact .inr (refused_sub (leafJob_allocs hB.list) send_callee (hr.trans (hr1.trans hr2)) hpc2 hr3 hx3)
  -- The body at the call of `send`.
  have hmine : ∀ q, ProverAsm.Transcript.X64Tier.ObserveSite.Wr balanceSite (c.S - 2456) (balancePs c.m0) st.data q → Mine c.S (balancePs c.m0) (psBlocks c pv ++ rest) c.m0 q := fun q hq ↦
    (wr_mine hE (by omega) hrsp hq).elim (fun hx ↦ .inr (.inl (Nat.lt_of_lt_of_le hx (by decide)))) fun hx ↦ .inl hx.1
  have hrsp2 : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
    rw [hc.rsp]
    show rspOf st.data - _ = _
    rw [hrsp]
    generalize rspOf c.m0 = x
    bv_omega
  have hb2 : Body c σ' lines (psBlocks c pv ++ rest) 8 st2.data := hb.walk hE (by omega) hrsp2 (hc.df.trans hk.df.symm) hc.kept hc.same hmine
  have stay1 : Stay c [(272, 296)] rest st.data st2.data := by
    refine ⟨fun o ho hr' ↦ hc.same _ fun hq ↦ ?_, fun b hx q hq ↦ hc.same q fun hq' ↦ ?_⟩
    · have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
      rcases wr_mine hE (by omega) hrsp hq with hq | ⟨-, hq⟩
      · exact (slot_cases H hE.args (F := 2456) (by omega) ho).1.2.2 ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hq (show 240 ≤ 288 by decide)⟩
      · rw [hn] at hq
        have := hr' (272, 296) (List.mem_singleton_self _)
        simp only at this
        omega
    · have ho := List.mem_append_right (psBlocks c pv) hx
      rcases wr_mine hE (by omega) hrsp hq' with hq' | ⟨⟨hq', -⟩, -⟩
      · exact hk.own_ps H ho hq (Nat.lt_of_lt_of_le hq' (by decide))
      · exact hk.own_stk H ho hq (stk_ret H hq')
  have hSS : c.S - 2456 - 8 = c.S - 2464 := by omega
  rw [hSS] at hpost
  have hg : (Transcript.observed sp (ss.getD 0 0)).ground = none := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp _).trans h.share.sent.1
  obtain ⟨pv', σ'', hb3, hs3, stay2, hreg3⟩ := hb2.sentBack hE (by omega) hc.rdi hg hpost hhole hsp3
  have stay : Stay c [(272, 296)] rest st.data st3.data := ⟨(stay1.fr.trans stay2.fr).mono (by decide), stay1.own.trans stay2.own⟩
  have hreg : ∀ r ∈ balanceSite.keep, calleeSaved r = true → reg st3.data r = reg st.data r := fun r h1 h2 ↦ (hreg3 r h2).trans (hkeep r h1)
  have inR : ∀ {b}, b ∈ F.blocks c.a ∨ b ∈ vb 24 z ∨ b ∈ formBlocks Fs 3 ∨ b ∈ Cs.blocks (busProofOf c.a s).claims → b ∈ rest := fun {b} hx ↦ by
    refine List.mem_append_left _ ?_
    rcases hx with hx | hx | hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  refine .inl ⟨hpc3.trans hret, pv', _, _, σ'', hb3, hs3, ?_, h.share.words0.keep hE hb hb3 stay (by decide) fun b hx ↦ inR (.inl (List.mem_cons_of_mem _ hx)), stay.fw h.share.wPtr (by decide) (by omega),
    stay.fw h.share.cwPtr (by decide) (by omega), h.share.point.keep stay (by decide) fun b hx ↦ inR (.inr (.inl hx)), h.share.claims.keep (stay.eqs (by decide) (by omega)) stay.own fun b hx ↦ inR (.inr (.inr (.inr hx))),
    fun l hl ↦ (h.share.forms l hl).keep (stay.eqs (by interval_cases l <;> decide) (by omega)) stay.own fun b hx ↦ inR (.inr (.inr (.inl (formBlocks_mem hl b hx)))), (hreg .r13 (by simp [balanceSite]) rfl).trans h.r13, ?_,
    hw1 ▸ stay.fw h.weightsCap (by decide) (by omega), stay.fw h.slots (by decide) (by omega)⟩
  · rw [shareAt_four, transcriptRun_bind, h.share.walked]
    simp [Script.sendE, transcriptRun, LeanVM.Prover.Script.bind]
  · rw [hreg .r14 (by simp [balanceSite]) rfl, h.r14, hs1]

end

#guard_axioms last_send

end

end ProverAsm.Bus.X64.Balance.CutState
