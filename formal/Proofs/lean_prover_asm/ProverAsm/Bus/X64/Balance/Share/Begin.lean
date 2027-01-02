module

public import ProverAsm.Bus.X64.Balance.Share.Sum
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Bus.X64.Balance.Send
import ProverAsm.Transcript.X64Tier.ObserveSite.ShareSpec
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The bytecode's share in `leaf::prove_balance`, from the sides' loop to the first round (directives 5321 to 5576)

- `value_sent`: the share's value is observed and sent (5552 to 5568).
- `head_step`: the loop over the rounds is set up (5568 to 5576).
- `share_step`: the whole stretch, from `AtClaims` to `AtRound` 0, or to a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Bus.X64.Balance.Share
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim dot)

set_option Elab.async false

public section

section
variable [Host] {k S0 Sw j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {sb wb : BitVec 64}

/-- The value's first two words, as the bytes of two limbs. -/
theorem value_bytes {x : E} (h0 : FW c st.data 208 (lwk 0 x).toNat) (h1 : FW c st.data 216 (lwk 1 x).toNat) : BytesAt st.data.dmem (bf c.m0 208) (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)) := fun i hi ↦ by
  have hlen : (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 := rfl
  have e : ∀ t < 2, ∀ j < 8, ∀ hi : 8 * t + j < (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length, (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1))[8 * t + j] = Sym.byteOf (ProverAsm.Transcript.X64Tier.ObserveSite.limbX x t) j := fun t ht j hj hi ↦ by
    have := ProverAsm.Transcript.X64Tier.ObserveSite.limbX_byte x t (by omega) j hj
    unfold E.toBytes at this
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  rw [hlen] at hi
  by_cases h : i < 8
  · have := e 0 (by decide) i h (by rw [hlen]; omega)
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [this]
    exact known_word h0 h
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 * 1 + j := ⟨i - 8, by omega⟩
    rw [e 1 (by decide) j (by omega) (by rw [hlen]; omega), BitVec.ofNat_add, ← BitVec.add_assoc, show bf c.m0 208 + BitVec.ofNat 64 (8 * 1) = bf c.m0 216 from bf_off _ _ _]
    exact known_word h1 (by omega)

/-- **The share's value is sent** (directives 5552 to 5568). `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem value_sent {x : E} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) (h : AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb x st.data) (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61)
    (hpc : st.pc = Host.addrOf (k + 5552)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5568) ∧ ∃ pv' σ'', AtSum c F z Fs Cs pv' s (Transcript.observed sp x) (bytes ++ x.toBytes) σ'' lines sb wb st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hb := h.sum.pre.ctx.body
  have hrsp : rspOf st.data = rspOf c.m0 - 2456#64 := hb.call.rsp
  have sl : ∀ i, frameAt st.data i = bf c.m0 i := fun i ↦ by show rspOf st.data + _ = _; rw [hrsp]; rfl
  have hpre : ProverAsm.Contract.Bus.AddScalarSite.SharePre c.rt (c.S - 2456) σ' sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv } x (balancePs c.m0) st.data :=
    ⟨hb.site hE h.sum.pre.ctx.sent (by omega) ProverAsm.Contract.Bus.AddScalarSite.shareSite rfl rfl, by rw [sl]; exact value_bytes h.w0 h.w1, h.rbx⟩
  obtain ⟨kd, hkd⟩ := transcript_placed hB (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  obtain ⟨ko, hko⟩ := transcript_placed hB (b := 3) (F := ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code) rfl
  have hob := ProverAsm.Transcript.X64Tier.ObserveSite.Share.observe_step hp (ProverAsm.Transcript.X64Tier.Callees.observe_spec_placed hko hkd) (by show 344 + 16 ≤ c.S - 2456; omega) hpre
  rw [show (⟨st.data, Host.addrOf (k + 5552)⟩ : MachineState) = st by rw [← hpc]] at hob
  refine (eventually_reaches hob).bind fun st1 ⟨⟨hpc1, hd1⟩, hr1⟩ ↦ ?_
  refine (eventually_reaches (ProverAsm.Transcript.X64Tier.ObserveSite.Share.send_call hp (by omega) hpre hpc1 hd1)).bind fun st2 ⟨⟨hpc2, hret, hc, hsp, hkeep, _⟩, hr2⟩ ↦ ?_
  refine (hb.sendCall (k := k) (s0 := s0) hB hS hE h.sum.pre.ctx.sent hl ProverAsm.Contract.Bus.AddScalarSite.shareSite (by decide) hpc2 hc hsp (hr.trans (hr1.trans hr2))).mono fun st3 hx3 ↦ ?_
  rcases hx3 with ⟨hpc3, pv', σ'', hb3, hs3, stay, hreg3⟩ | hx3
  swap
  · exact .inr hx3
  have sX : Stay c (wrs ProverAsm.Contract.Bus.AddScalarSite.shareSite) [(wb, 384), (sb, 384)] st.data st3.data := stay.sub fun b hb ↦ List.mem_append_right _ hb
  exact .inl ⟨hpc3.trans hret, pv', σ'', h.sum.pre.keep hE hb3 hs3 (stay.sub fun b hb ↦ List.mem_append_left _ hb) (by decide), (hreg3 .r13 rfl).trans ((hkeep .r13 (by simp [ProverAsm.Contract.Bus.AddScalarSite.shareSite])).trans h.sum.r13),
    sX.fw h.sum.buf (by decide) (by omega), (Eqs.ofOwn sX.own (.inr ⟨_, List.mem_cons_self, rfl, by rw [h.sum.pre.wLen]⟩)).es h.sum.weights, (Eqs.ofOwn sX.own (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by rw [slots_len]⟩)).es h.sum.slots⟩

omit [Host] in
/-- **The share before its first round.** -/
theorem shareAt_zero (a : BalanceArgs) {s : BusState} {sp0 sp : Sponge} {bytes : List UInt8} (h : transcriptRun (busAt a.L a.colsA 2) sp0 = some (s, sp, bytes)) :
    let slots := bytecodeSlotsA a.L.bytecode.toArray a.L.logBytecode (s.point.take a.L.logBytecode)
    transcriptRun (shareAt a 0) sp0 = some ((s, s.w.toArray, slots), Transcript.observed sp (dot s.w slots.toList), bytes ++ (dot s.w slots.toList).toBytes) := by
  intro slots
  unfold shareAt
  rw [transcriptRun_bind, h]
  simp [Script.sendE, sumcheckBy, transcriptRun, LeanVM.Prover.Script.bind, slots]

/-- **The loop over the rounds is set up** (directives 5568 to 5576). -/
theorem head_step (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : AtSum c F z Fs Cs pv s sp bytes σ' lines sb wb st.data) (hw : transcriptRun (shareAt c.a 0) c.a.ps.sponge = some ((s, s.w.toArray, theSlots c s), sp, bytes))
    (hpc : st.pc = Host.addrOf (k + 5568)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5576) ∧ AtRound c 0 F z Fs Cs wb sb pv s s.w.toArray (theSlots c s) sp bytes σ' lines st'.data) st := by
  have hb := h.pre.ctx.body
  have wl : s.w.toArray.size = 16 := by rw [List.size_toArray, h.pre.wLen]
  have sl : (theSlots c s).size = 16 := slots_len c s
  let vs : List (BitVec 64) := [0, wb, sb]
  have hrs : Share.atE.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine hb.go (A := Share.atE) (vs := vs) hE hS hp Share.wE hrs trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.r13, trivial⟩ ⟨⟨rfl, fwin h.buf rfl⟩, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial⟩ ⟨fun st1 hl _ ↦ .done _ ⟨hl.2.2, ?_⟩, trivial⟩
  obtain ⟨g1, g2⟩ := h.pre.walk (wb := []) (bs := [(wb, 384), (sb, 384)]) (lim := [(0, 216, 224), (0, 72, 80), (0, 24, 32)]) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel)
    (fun p hp ↦ .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
  refine ⟨⟨?_, g1.ctx.sent, hw, ⟨wl, sl⟩, g1.ctx.words0, g1.ctx.wPtr, g1.ctx.cwPtr, g1.ctx.point, g1.ctx.claims, g1.ctx.forms, ?_, (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by rw [slots_len]⟩)).es h.slots⟩, by decide,
    tmpl_reg (st := st) hl (v := .var 19) (by decide +kernel), ?_, tmpl_reg (st := st) hl (v := .var 20) (by decide +kernel), ?_, ?_, ?_, fwout hrs hl (x := .lit 0) (by decide +kernel) rfl⟩
  · rw [wl, sl]
    simpa only [rest0, List.append_assoc] using g1.ctx.body
  · rw [List.toList_toArray]
    exact (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_self, rfl, by rw [h.pre.wLen]⟩)).es h.weights
  · rw [tmpl_reg (st := st) hl (v := .lit 16) (by decide +kernel), wl]
    rfl
  · rw [tmpl_reg (st := st) hl (v := .lit 16) (by decide +kernel), sl]
    rfl
  · rw [wl]
    exact fwout hrs hl (x := .lit 16) (by decide +kernel) rfl
  · rw [sl]
    exact fwout hrs hl (x := .lit 16) (by decide +kernel) rfl

/-- **Stretch 12** (directives 5321 to 5576): from the end of the sides' loop to the first round of the share, or to a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem share_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) {fs : List (Array BusForm)} {cs : List ColumnClaim}
    (h : AtClaims c F z Fs Cs pv s fs cs sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5321)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5576) ∧ ∃ wb sb pv' ws ss sp' bytes' σ'' lines', AtRound c 0 F z Fs Cs wb sb pv' s ws ss sp' bytes' σ'' lines' st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  refine (eventually_reaches (found_step hE hS2 hp h hpc)).bind fun st1 ⟨⟨pc1, hx, p, hP, h1⟩, hr1⟩ ↦ ?_
  have r1 := hr.trans hr1
  obtain ⟨k1, k2, -⟩ := kappa_le hE hx
  refine (eventually_reaches (setup_step hB hS hE hp hx hP h1 pc1 r1)).bind fun st2 ⟨h2, hr2⟩ ↦ h2.elim (fun ⟨pc2, σ2, sb, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have r2 := r1.trans hr2
  refine (eventually_reaches (slots_loop hB hS hbud ho hE hp hP k1 k2 15 0 rfl h2 pc2 r2)).bind fun st3 ⟨h3, hr3⟩ ↦ h3.elim (fun ⟨pc3, σ3, l3, wb, h3⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have r3 := r2.trans hr3
  refine (eventually_reaches (copy_step hB hS hE hp h3 pc3)).bind fun st4 ⟨⟨pc4, h4⟩, hr4⟩ ↦ ?_
  refine (eventually_reaches (sum_step hE hS2 hp h4 pc4)).bind fun st5 ⟨⟨pc5, h5⟩, hr5⟩ ↦ ?_
  have hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61 := by
    have := hE.short (by
      rw [(hE.busAt_length (by decide) hx).1]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    omega
  refine (value_sent hB hS hE hp h5 hl pc5 (r3.trans (hr4.trans hr5))).bind fun st6 h6 ↦ h6.elim (fun ⟨pc6, pv6, σ6, h6⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  exact (head_step hE hS2 hp h6 (shareAt_zero c.a hx) pc6).mono fun st7 ⟨pc7, h7⟩ ↦ .inl ⟨pc7, _, _, _, _, _, _, _, _, _, h7⟩

/-- **The whole share** (directives 5321 to 5907): from the end of the sides' loop to the end of the loop over the rounds, or to a refused allocation. -/
theorem shares_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) {fs : List (Array BusForm)} {cs : List ColumnClaim}
    (h : AtClaims c F z Fs Cs pv s fs cs sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5321)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5907) ∧ ∃ wb sb pv' ws ss sp' bytes' σ'' lines', AtFolded c F z Fs Cs wb sb pv' s ws ss sp' bytes' σ'' lines' st'.data) ∨ BalanceRefused k s0 st') st := by
  refine (eventually_reaches (share_step hB hS hbud ho hE hp h hpc hr)).bind fun st1 ⟨h1, hr1⟩ ↦ h1.elim (fun ⟨pc1, _, _, _, _, _, _, _, _, _, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  exact (rounds_step hB hp hS hE h1 pc1 (hr.trans hr1)).mono fun st2 h2 ↦ h2.imp_left fun ⟨pc2, wb, sb, pv', ws, ss, sp', bytes', σ'', h2⟩ ↦ ⟨pc2, wb, sb, pv', ws, ss, sp', bytes', σ'', _, h2⟩

#guard_axioms share_step
#guard_axioms shares_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
