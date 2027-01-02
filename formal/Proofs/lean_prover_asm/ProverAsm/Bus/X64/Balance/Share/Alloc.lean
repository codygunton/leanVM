module

public import ProverAsm.Bus.X64.Balance.Share.Found
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Bus.X64.Balance.Share.Round
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Bus.X64.Balance.AtPoint
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The allocations before the bytecode's share (directives 5435 to 5448, 5981 to 6002)

- `Pre.alloc`: the return of a call that allocates: a null pointer, or a new block beside the held ones.
- `null_stop`: from the code's branch for a null pointer to `raw_vec::handle_error`, a named end.
- `setup_step`: from the bytecode's block (`AtFound`) to the first slot (`AtSlot`); the point has at least `κ` coordinates, so the slice of it never panics.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Bus.X64.Balance.Share
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

set_option Elab.async false

@[expose] public section

/-- The bytecode's slots at the point's first coordinates. -/
def theSlots (c : Call) (s : BusState) : Array E := bytecodeSlotsA c.a.L.bytecode.toArray c.a.L.logBytecode (s.point.take c.a.L.logBytecode)

/-- **Slot `j` is next** (directive 5448): the slots before it are in the buffer `sb`. RBX and R15 are the point's buffer and `κ`, R14 the coordinate past its tag, RBP the slot's place. -/
structure AtSlot [Host] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (sb p : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pre : Pre c F z Fs Cs pv s sp bytes σ' lines [(sb, 384)] m
  rbx : reg m .rbx = z.1
  r15 : reg m .r15 = BitVec.ofNat 64 c.a.L.logBytecode
  r13 : reg m .r13 = BitVec.ofNat 64 16
  r12 : reg m .r12 = BitVec.ofNat 64 j
  r14 : reg m .r14 = off p (32 * j) + BitVec.ofNat 64 8
  rbp : reg m .rbp = off sb (24 * j)
  buf : FW c m 56 sb.toNat
  slots : EsAt m.dmem sb ((theSlots c s).toList.take j)

end

public section

section
variable [Host] {k S0 Sw i n : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st st1 : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {X : List (BitVec 64 × Nat)} {m : MachineData} {L : List (Nat × Nat)}

/-- **The return of an allocation** of `n` bytes, called from the body. `Y`: the blocks beside that are the same since `m`. -/
theorem Pre.alloc {al : BitVec 64 → Prop} {Sr : Nat} {Y : List (BitVec 64 × Nat)} (hY : ∀ b ∈ Y, b ∈ X) (hS1 : Sr + 2464 ≤ c.S) (hE : AtEntry c) (h : Pre c F z Fs Cs pv s sp bytes σ' lines X m) (h1 : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) 8 st1.data) (h2 : Sent c pv sp bytes σ' st1.data)
    (h3 : Stay c L (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ Y)) m st1.data) (hc : (ctxClear L && clear L 1096) = true) (hn : 0 < n) (hret : retOf st1.data = Host.addrOf (k + i))
    (hrun : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st1.data ∧ rspOf st'.data = rspOf st1.data + 8#64 ∧ (∃ σ'', Allocated c.rt Sr σ' σ'' st1.data st'.data (reg st'.data .rax) n al Host.refuses) ∧ st'.data.df = false) st1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i) ∧ rspOf st'.data = rspOf st1.data + 8#64 ∧ Stay c L Y m st'.data ∧ Stay c [] X st1.data st'.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) ∧
      ∃ σ'', (reg st'.data .rax = 0 ∧ Host.refuses ∧ Pre c F z Fs Cs pv s sp bytes σ'' lines X st'.data) ∨
        (reg st'.data .rax ≠ 0 ∧ al (reg st'.data .rax) ∧ Pre c F z Fs Cs pv s sp bytes σ'' lines (X ++ [(reg st'.data .rax, n)]) st'.data)) st1 := by
  have H := hE.home
  have hk1 := h1.call
  refine hrun.mono fun st' ⟨hpc, hsp, ⟨σ'', hp, hcase, hhole⟩, hdf⟩ ↦ ⟨hpc.trans hret, hsp, ?_⟩
  have hsp' : rspOf st'.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp, hk1.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have stay : Stay c [] (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) st1.data st'.data :=
    ⟨frSame_rt H hE.args hk1 (Sr := Sr) (by omega) hp fun _ _ hq ↦ hq.elim, ownSame_rt H hk1 (by decide) (Sr := Sr) (by omega) hp (fun b hb ↦ hb) fun _ _ _ _ hq ↦ hq⟩
  have stay' : Stay c L (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ Y)) m st'.data := by
    have := h3.trans (stay.sub fun b hb ↦ by
      simp only [List.mem_append] at hb ⊢
      exact hb.imp_right (·.imp_right (hY b)))
    rwa [List.append_nil] at this
  have hps : ∀ q, InRange (balancePs c.m0) 288 q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hp.2.2.2.1 q fun hx ↦ by
    have back : RtMem σ' c.T lines st1.data.dmem q → False := fun hx ↦ (hk1.back hx).elim (H.ps_rt hq).2 (H.ps_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact back (.inl hx)
    · exact H.stk_blocks (stk_ret H (hk1.callee_ret (Sr := Sr) H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (by omega)))) ⟨_, List.mem_cons_self, hq⟩
    · exact hx
    · exact back (.inr (.inl hx))
  have sub : ∀ b ∈ X, b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have fin : ∀ X', (∀ b, b ∈ psBlocks c pv → b ∈ σ''.live) → Body c σ'' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X')) 0 st'.data → Pre c F z Fs Cs pv s sp bytes σ'' lines X' st'.data := fun X' hl hb ↦
    h.keep hE hb (h2.keep (fun b hb _ ↦ hl b hb) hps (stay.own.sub fun b hb ↦ List.mem_append_left _ hb)) (stay'.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hc
  have lv : ∀ b ∈ psBlocks c pv, b ∈ σ'.live := fun b hb ↦ hk1.own.live b (List.mem_append_left _ hb)
  refine ⟨stay'.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb), stay.sub sub, hp.1.1, σ'', ?_⟩
  rcases hcase with ⟨h0, hlv, why⟩ | ⟨h0, ⟨-, -, hm3⟩, hal, hlv⟩
  · refine .inl ⟨h0, why, fin X (fun b hb ↦ hlv ▸ lv b hb) (h1.rtCall (old := []) (new := []) hE (Sr := Sr) (by omega) hp hhole hsp' hdf (fun b ↦ by rw [hlv]; simp) (fun b hb ↦ by cases hb) (fun q hq ↦ hq.elim) (fun q hq ↦ hq.elim) (fun q hq ↦ hq.elim)
      (fun b hb ↦ by cases hb) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk1))⟩
  generalize hpp : reg st'.data .rax = p at *
  have hnb : ∀ q, InRange p n q → σ'.own q ∨ (st1.data.dmem.get? q).isNone := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    rcases (hm3 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have fresh : (p, n) ∉ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := fun hx ↦ hk1.own_rt hx (inRange_self hn) ((hnb p (inRange_self hn)).elim .inl fun h ↦ .inr (.inl h))
  refine .inr ⟨h0, hal, fin _ (fun b hb ↦ hlv ▸ List.mem_cons_of_mem _ (lv b hb)) (h1.rtCall (old := []) (new := [(p, n)]) hE (Sr := Sr) (by omega) hp hhole hsp' hdf
    (fun b ↦ by rw [hlv]; simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, or_false]; exact or_comm) (fun b hb ↦ by cases hb) (fun q hq ↦ hq.elim) (fun q hq ↦ hq.elim) (fun q hq ↦ hq.elim)
    (fun b hb ↦ .inr fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hb
      exact (hnb q hq).imp_right .inl)
    (fun b hb ↦ by
      simp only [List.mem_append, List.mem_singleton] at hb ⊢
      rcases hb with hb | hb | hb | hb
      · exact .inl ⟨.inl hb, List.not_mem_nil⟩
      · exact .inl ⟨.inr (.inl hb), List.not_mem_nil⟩
      · exact .inl ⟨.inr (.inr hb), List.not_mem_nil⟩
      · exact .inr hb) ?_)⟩
  have e : (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ (X ++ [(p, n)]))).Perm ((p, n) :: (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X))) := by
    simp only [← List.append_assoc]
    exact List.perm_append_singleton _ _
  exact e.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, own_nodup hk1⟩)

/-- What the allocator takes at a call from the body. -/
theorem Body.allocPre {own : List (BitVec 64 × Nat)} {m : MachineData} {Sr : Nat} (hS1 : Sr + 2464 ≤ c.S) (hE : AtEntry c) (h : Body c σ' lines own 8 m) : RtPre c.rt Sr σ' m ∧ CallRule m := by
  exact ⟨h.call.rtPre hE.home (Sr := Sr) (by decide) (by omega), h.call.rule hE.home (by decide) (by omega)⟩

/-- **The code's branch for a null pointer**, at 5988 and at 5998, calls `raw_vec::handle_error`. -/
theorem null_exit (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : Pre c F z Fs Cs pv s sp bytes σ' lines X st.data) (hpc : st.pc = Host.addrOf (k + 5988) ∨ st.pc = Host.addrOf (k + 5998)) :
    Eventually (step1 Host.exe) ProverAsm.Whir.Rec.Kit.RefusedAt st := by
  have hb := h.ctx.body
  rcases hpc with hpc | hpc
  · refine hb.go (A := Share.atX 5988 5992) (vs := []) (rs := []) hE hS hp Share.wX0 rfl trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), trivial⟩ trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨fun st' hl _ ↦ .done _ (.inl ⟨hl.2.2.1, ?_⟩), trivial⟩
    rw [tmpl_reg (st := st) hl (v := .lit 8) (by decide +kernel)]
    exact (by decide : BitVec.ofNat 64 8 ≠ 0)
  · refine hb.go (A := Share.atX 5998 6002) (vs := []) (rs := []) hE hS hp Share.wX1 rfl trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), trivial⟩ trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨fun st' hl _ ↦ .done _ (.inl ⟨hl.2.2.1, ?_⟩), trivial⟩
    rw [tmpl_reg (st := st) hl (v := .lit 8) (by decide +kernel)]
    exact (by decide : BitVec.ofNat 64 8 ≠ 0)

/-- **A refused allocation of the code `F`** is a named end of its stage. -/
theorem stageOf_lib {D : List Directive} {lo hi j : Nat} {d : List ClaimSite} {l f : Label} {c0 r : MachineState} (hm : (j, some l) ∈ callsIn D lo hi) (hl : allocOf.lookup l = some (f, (· = 0))) (hr : Reaches s0 c0)
    (hc : c0.pc = Kraken.label! f) (hret : retOf c0.data = Host.addrOf (k + (j + 1))) (hcr : Reaches c0 r) (hpc : r.pc = Host.addrOf (k + (j + 1))) (hsp : rspOf r.data = rspOf c0.data + 8#64) (h0 : reg r.data .rax = 0)
    (hrs : Reaches r st) (hx : RefusedExit st) : StageStop { stageOf D k lo hi with disps := d } s0 st := by
  refine .lib (c := ⟨f, Host.addrOf (k + (j + 1)), (· = 0), RefusedExit, fun _ _ ↦ True⟩) (List.mem_filterMap.mpr ⟨(j, l), List.mem_map.mpr ⟨(j, some l), hm, rfl⟩, ?_⟩) hx ⟨c0, r, ⟨hr, hc, hret⟩, hcr, hpc, hsp, h0, trivial, hrs⟩
  simp only [hl, Option.map_some]

/-- The same for `prove_balance`: the call at directive `j` of the function `f` answered a null pointer. -/
theorem null_stop {j : Nat} {l f : Label} {c0 r : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hi : (j, some l) ∈ callsIn balanceCode 0 balanceCode.length) (hl : allocOf.lookup l = some (f, (· = 0))) (hr : Reaches s0 c0)
    (hc : c0.pc = Kraken.label! f) (hret : retOf c0.data = Host.addrOf (k + (j + 1))) (hcr : Reaches c0 r) (hpc : r.pc = Host.addrOf (k + (j + 1))) (hsp : rspOf r.data = rspOf c0.data + 8#64) (h0 : reg r.data .rax = 0)
    (hrs : Reaches r st) (hx : RefusedExit st) : BalanceRefused k s0 st :=
  let ⟨calls, hcs⟩ := leafJob_allocs hB.list
  ⟨calls, hcs, stageOf_lib (D := balanceCode) (lo := 0) (hi := balanceCode.length) hi hl hr hc hret hcr hpc hsp h0 hrs hx⟩

omit [Host] in
theorem malloc_site : (5441, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel
omit [Host] in
theorem rust_site : (5481, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- **The bytecode is no longer than the trees**, so the point has its coordinates. -/
theorem kappa_le (hE : AtEntry c) (hx : transcriptRun (busAt c.a.L c.a.colsA 2) c.a.ps.sponge = some (s, sp, bytes)) : c.a.L.logBytecode ≤ s.point.length ∧ 0 < s.point.length ∧ s.point.length ≤ 64 := by
  have h := (hE.busAt_length (by decide) hx).2.2 (by decide)
  rw [h]
  exact ⟨hE.bytecode_le, hE.depth_pos, hE.depth_le⟩

omit [Host] in
theorem cmp_ult64 {x y : BitVec 64} {b : Bool} (h : CmpOp.apply .ult .W64 x y = b) : b = decide (x.toNat < y.toNat) := by
  rw [← h]
  simp [CmpOp.apply, low_W64, BitVec.ult]

/-- A region of the inputs is apart from a GOT slot. -/
theorem inputs_got (hE : AtEntry c) {m : MachineData} {b : BitVec 64} {n : Nat} {l : Label} (hl : l ∈ runtimeSyms) (hs : Seen c.S c.m0 64 m.dmem (b, n)) (hg : Seen c.S c.m0 64 m.dmem (gotAddr l, 8)) (hi : ∀ t < n, c.a.inputs (b + BitVec.ofNat 64 t)) :
    Apart b n (gotAddr l) 8 := seen_apart hs hg fun q hq hq' ↦ by
  obtain ⟨t, ht, rfl⟩ := exists_off hq
  obtain ⟨u, hu, e⟩ := exists_off hq'
  refine hE.call.inputsGot _ (hi t ht) l hl u hu ?_
  rw [← e]
  exact inRange_self Nat.zero_lt_one

omit [Host] in
/-- No slot yet. -/
theorem esAt_nil (d : DataMem) (b : BitVec 64) : EsAt d b [] := ⟨Nat.le_of_lt b.isLt, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

/-- **The slots' buffer** (directives 5435 to 5447). -/
theorem setup_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) {p : BitVec 64} (hx : transcriptRun (busAt c.a.L c.a.colsA 2) c.a.ps.sponge = some (s, sp, bytes))
    (hP : BlockPlace c p) (h : AtFound c F z Fs Cs pv s sp bytes σ' lines p st.data) (hpc : st.pc = Host.addrOf (k + 5435)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5448) ∧ ∃ σ'' sb, AtSlot c F z Fs Cs pv s sp bytes σ'' lines sb p 0 st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have hb := h.pre.ctx.body
  obtain ⟨k1, k2, k3⟩ := kappa_le hE hx
  obtain ⟨-, -, -, -, -, -, hmal, -⟩ := hB.contracts.1
  have hlen : 2 < (sidesOf c.a.L).1.length := by simp [sidesOf, frameworkPush]
  have msym : "malloc" ∈ runtimeSyms := by decide +kernel
  obtain ⟨w1, w2, w3, -⟩ := hP.words st.data.dmem fun q hq ↦ hb.inputs hE hq
  have hκ : (BitVec.ofNat 64 c.a.L.logBytecode).toNat = c.a.L.logBytecode := BackWalks.ofNat_lt (by omega)
  have hz : (BitVec.ofNat 64 s.point.length).toNat = s.point.length := BackWalks.ofNat_lt (by omega)
  have w1 := wordAt_of_usizeAt w1
  have w2 := wordAt_of_usizeAt w2
  have w3 := wordAt_of_usizeAt w3
  rw [← hκ] at w3
  let blk : BitVec 64 := off (reg c.m0 .rsi) (40 * 2)
  let sixteen : BitVec 64 := BitVec.ofNat 64 16
  let κ : BitVec 64 := BitVec.ofNat 64 c.a.L.logBytecode
  let ze : BitVec 64 := BitVec.ofNat 64 s.point.length
  obtain ⟨⟨hg, -⟩, hgw⟩ := got_region hE hb msym
  have hi : ∀ t < 40, c.a.inputs (blk + BitVec.ofNat 64 t) := fun t ht ↦ push_in hE hlen ht
  have hsn : Seen c.S c.m0 64 st.data.dmem (blk, 40) := inputSeen hE hb (by decide) (push_slot_nw hE hlen) hi
  let vs : List (BitVec 64) := [blk, gotAddr "malloc", 0, z.1, ze, 0, 0, p, sixteen, κ]
  have hrs : Share.atK.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(blk, 40), (gotAddr "malloc", 8)] := rfl
  have hra : AllOf (Seen c.S c.m0 64 st.data.dmem) [(blk, 40), (gotAddr "malloc", 8)] := ⟨hsn, hg, trivial⟩
  have hpw : ([(blk, 40), (gotAddr "malloc", 8)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_cons.mpr ⟨fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact inputs_got hE msym hsn hg hi, List.pairwise_singleton _ _⟩
  have rax : reg st.data .rax = blk + BitVec.ofInt 64 0 := by rw [h.rax, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine hb.go (A := Share.atK) (vs := vs) hE hS2 hp Share.wK hrs hra hpw hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rbx, h.rdx, rax, h.r14, h.r13, trivial⟩ ⟨⟨rfl, hgw⟩, ⟨rfl, w1⟩, ⟨rfl, w2⟩, ⟨rfl, w3⟩, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
    ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl hrl ↦ ?_, trivial⟩
  · have h1 := hl.2.1.1
    simp only [SBool.eval, Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := of_decide_eq_false (cmp_ult64 h1.1).symm
    have h3 := of_decide_eq_false (cmp_eq64 h1.2).symm
    have h2 : ¬ κ.toNat < ze.toNat := h2
    have h3 : ¬ κ = ze := h3
    have e1 : κ.toNat = c.a.L.logBytecode := hκ
    have e2 : ze.toNat = s.point.length := hz
    exact absurd (BitVec.eq_of_toNat_eq (by omega)) h3
  obtain ⟨g1, g2, g3⟩ := h.pre.ctx.leaf (wb := []) (bs := []) (o := 0) (δ' := 8) (lim := [(0, 0, 8)]) hE hS2 hrs hra hpw hl (by decide +kernel) rfl (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb)
    fun b hb ↦ by cases hb
  have hrdi : (reg st1.data .rdi).toNat = 384 := by
    rw [tmpl_reg (st := st) hl (v := .lit 384) (by decide +kernel)]
    rfl
  obtain ⟨a1, a2⟩ := g1.allocPre (Sr := S0) (by omega) hE
  have hrun := hmal σ' st1.data ⟨a1, by rw [hrdi]; decide, a2⟩
  simp only [hrdi] at hrun
  rw [show (⟨st1.data, Kraken.label! "malloc"⟩ : MachineState) = st1 by rw [← hl.2.2.1]] at hrun
  refine (eventually_reaches (h.pre.alloc (Sr := S0) (Y := []) (fun b hb ↦ hb) (by omega) hE g1 g2 g3 (by decide) (by decide) hl.2.2.2 hrun)).bind fun st2 ⟨⟨hpc2, hsp2, _, _, reg2, σ2, hc2⟩, hr2⟩ ↦ ?_
  have rg : ∀ {r : Reg64} {x : Sym}, calleeSaved r = true → Share.wK.S1.reg r = some x → reg st2.data r = x.eval (Share.atK.envAt k (ghosts c.m0 2456 vs) st.data) := fun h1 h2 ↦ (reg2 _ h1).trans (tmpl_reg (st := st) hl h2)
  generalize hq : reg st2.data .rax = sb at hc2
  let vs2 : List (BitVec 64) := [0, 0, 0, z.1, 0, 0, 0, p, sixteen, κ, sb]
  have hrs2 : Share.atM.regions (ghosts c.m0 2456 vs2) = frameReg c.m0 2456 64 :: [] := rfl
  obtain ⟨X2, hb2⟩ : ∃ X, Pre c F z Fs Cs pv s sp bytes σ2 lines X st2.data := hc2.elim (fun h ↦ ⟨_, h.2.2⟩) fun h ↦ ⟨_, h.2.2⟩
  refine hb2.ctx.body.go (A := Share.atM) (vs := vs2) hE hS2 hp Share.wM hrs2 trivial .nil hpc2 ⟨hb2.ctx.body.call.rsp.trans (body_rsp 2456), rg (r := .rbx) (x := .var 21) rfl (by decide +kernel), hq, rg (r := .r15) (x := .var 27) rfl (by decide +kernel),
    rg (r := .r14) (x := .var 25) rfl (by decide +kernel), rg (r := .r13) (x := .var 26) rfl (by decide +kernel), trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · have h0 : sb = 0 := by
      have := hl3.2.1.1
      simp only [SBool.eval, Sym.eval] at this
      rw [and_self64] at this
      exact BitVec.eq_of_toNat_eq (of_decide_eq_true (BackWalks.eq_zero this).symm)
    obtain ⟨q1, -⟩ := hb2.walk (wb := []) (bs := []) (lim := [(0, 64, 72)]) hE hS2 hrs2 trivial .nil hl3 (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
    refine (eventually_reaches (null_exit hE hS2 hp q1 (.inl hl3.2.2))).mono fun st4 ⟨h4, hr4⟩ ↦ .inr ?_
    exact null_stop hB malloc_site rfl (hr.trans hrl) hl.2.2.1 hl.2.2.2 hr2 hpc2 hsp2 (hq.trans h0) (hr3.trans hr4) (h4.exit (hc2.resolve_right fun h ↦ h.1 h0).2.1)
  · have h0 : sb ≠ 0 := fun h0 ↦ by
      have := hl3.2.1.1
      simp only [SBool.eval, Sym.eval] at this
      rw [and_self64] at this
      exact of_decide_eq_false (BackWalks.eq_zero this).symm (congrArg BitVec.toNat h0)
    obtain ⟨-, -, hb3⟩ := hc2.resolve_left fun h ↦ h0 h.1
    obtain ⟨q1, -⟩ := hb3.walk (wb := []) (bs := []) (lim := [(0, 64, 72)]) hE hS2 hrs2 trivial .nil hl3 (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
    refine .done _ (.inl ⟨hl3.2.2, σ2, sb, q1, tmpl_reg (st := st2) hl3 (v := .var 21) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 27) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 26) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .lit 0) (by decide +kernel),
      (tmpl_reg (st := st2) hl3 (v := .bin .add .W64 (.lit 8) (.var 25)) (by decide +kernel)).trans ?_, (tmpl_reg (st := st2) hl3 (v := .var 28) (by decide +kernel)).trans ?_, fwout hrs2 hl3 (x := .var 28) (by decide +kernel) rfl, esAt_nil _ _⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) p = off p (32 * 0) + BitVec.ofNat 64 8
      rw [add64, off, show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_comm]
    · show sb = off sb (24 * 0)
      rw [off, show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]

#guard_axioms setup_step
#guard_axioms Pre.alloc
#guard_axioms null_stop

end

end

end ProverAsm.Bus.X64.Balance.CutState
