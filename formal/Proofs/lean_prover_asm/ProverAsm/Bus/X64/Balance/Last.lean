module

public import ProverAsm.Bus.X64.Balance.Send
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
  obtain ⟨kd, hkd⟩ := transcript_placed hB (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  obtain ⟨ko, hko⟩ := transcript_placed hB (b := 3) (F := ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code) rfl
  have hob := ProverAsm.Transcript.X64Tier.ObserveSite.observe_step hp (ProverAsm.Transcript.X64Tier.Callees.observe_spec_placed hko hkd) (by show 344 + 16 ≤ c.S - 2456; omega) hpre
  have hst : st = ⟨st.data, Host.addrOf (k + 5909)⟩ := by rw [← hpc]
  rw [← hst] at hob
  refine (eventually_reaches hob).bind fun st1 ⟨⟨hpc1, hd1⟩, hr1⟩ ↦ ?_
  refine (eventually_reaches (ProverAsm.Transcript.X64Tier.ObserveSite.send_call hp (by omega) hpre hpc1 hd1)).bind fun st2 ⟨⟨hpc2, hret, hc, hsp, hkeep⟩, hr2⟩ ↦ ?_
  refine (hb.sendCall (k := k) (s0 := s0) hB hS hE h.share.sent hl balanceSite (by decide) hpc2 hc hsp (hr.trans (hr1.trans hr2))).mono fun st3 hx3 ↦ ?_
  rcases hx3 with ⟨hpc3, pv', σ'', hb3, hs3, stay, hreg3⟩ | hx3
  swap
  · exact .inr hx3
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
