module

public import ProverAsm.Bus.X64.Table.Prove.Msg.SmallEnt
public import ProverAsm.Bus.X64.Table.Prove.Bind.SmallCall
import ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandJob
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Driver
import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.Table.Prove.Msg.PushedFrame
import ProverAsm.Bus.X64.BodyKit.Pushed
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, fewer than eight rows a half: the two messages (1948 to 1984)

- `msg_pre`, `msg_step`: a call of `message_small` with its result at 704 of the frame; its stops are refused allocations.
- `msg_one`, `msg_two`: the message with the endpoint at zero, then the one with the endpoint at one. `OneAt`, `TwoAt`: the states after them.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf SmallMsg)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at)
open ProverAsm.Bus.X64.Table (WAt SplatsAt)
open ProverAsm.Bus.X64.Table.Exp (ValW)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false

@[expose] public section

/-- The message with the endpoint at zero, or at one. -/
abbrev smallMsgOf (c : TCall) (r i : Nat) (d : Driver) (one : Bool) : E × E := messageSmall (tab d i).form (got c r i d).1 d.eqr (2 ^ varAt c.a r) one

/-- **The state while the messages are made**: both `Vec`s of `entries`, the state in its buffer `v`; the thread holds `xb` besides. -/
structure StV [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  ent : Ent c r i g q rs (xb ++ [(v, 192 * widthOf i d)]) σ' lines P d sp bytes pv m
  few : 2 ^ varAt c.a r < 8
  vec : FW c m 432 (widthOf i d) ∧ FW c m 528 v.toNat
  align : v.toNat % 64 = 0
  state : ∀ j < widthOf i d, X8At m.dmem (off v (192 * j)) ((got c r i d).1 j)

/-- **After the first message** (1972): its endpoint at 352 and 544, its quadratic coefficient at 96 and in R15, and the arguments of the second call. -/
structure OneAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  st : StV c r i g q rs v [(p, 64 * ncols c i)] σ' lines P d sp bytes pv m
  buf : FW c m 32 p.toNat ∧ FW c m 160 (ncols c i)
  half : FW c m 1008 (2 ^ varAt c.a r)
  rdi : reg m .rdi = tf c.m0 704
  rsi : reg m .rsi = off (recOf P i) 56
  rdx : reg m .rdx = v
  rcx : reg m .rcx = BitVec.ofNat 64 (widthOf i d)
  r8 : reg m .r8 = P.eqr.1
  r9 : reg m .r9 = BitVec.ofNat 64 (2 ^ varAt c.a r)
  endpoint : LowAt m.dmem (tf c.m0 352) (smallMsgOf c r i d false).1 ∧ FW c m 544 (F192.ofE (smallMsgOf c r i d false).1).c2.toNat
  quadratic : LowAt m.dmem (tf c.m0 96) (smallMsgOf c r i d false).2 ∧ reg m .r15 = (F192.ofE (smallMsgOf c r i d false).2).c2

/-- **After both messages** (1984): the values' buffer is freed, the second endpoint is at 320 and 896. -/
structure TwoAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  st : StV c r i g q rs v [] σ' lines P d sp bytes pv m
  zero : LowAt m.dmem (tf c.m0 352) (got c r i d).2.1 ∧ FW c m 544 (F192.ofE (got c r i d).2.1).c2.toNat
  one : LowAt m.dmem (tf c.m0 320) (got c r i d).2.2.1 ∧ FW c m 896 (F192.ofE (got c r i d).2.2.1).c2.toNat
  quadratic : LowAt m.dmem (tf c.m0 96) (got c r i d).2.2.2 ∧ reg m .r15 = (F192.ofE (got c r i d).2.2.2).c2

end

theorem msg_site : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains messageSmallLabel = true := by
  have h : (callsIn tableCode 0 tableCode.length).contains (1957, some messageSmallLabel) = true := by set_option maxRecDepth 100000 in decide +kernel
  exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, List.contains_iff_mem.mp h, rfl⟩, by decide +kernel⟩)

public section

section
variable [Host] {c : TCall} {k r i Sm Sr : Nat} {g q p v : BitVec 64} {rs : List (BitVec 64)} {xb xb' own : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- **`StV` across a step.** -/
theorem StV.stay (he : Entry c) (H : HomeC c) (h : StV c r i g q rs v xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs (xb' ++ [(v, 192 * widthOf i d)]) P d pv) m')
    (hb : ∀ b ∈ ownE c i g q rs [(v, 192 * widthOf i d)] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hc : (entClear L && clearAll L [432, 528]) = true := by decide) :
    StV c r i g q rs v xb' σ'' lines' P d sp bytes pv m' := by
  simp only [entClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, -⟩, c8⟩ := hc
  exact ⟨h.ent.stay he H s hk (fun b hx ↦ hb b (ownE_base hx)) (fun b hx ↦ hb b (ownE_ent hx)) h14 h12 (by simp only [c1, c2, c3, c4, Bool.and_self]) c5 c6, h.few, ⟨s.word c8 (by decide) h.vec.1, s.word c8 (by decide) h.vec.2⟩, h.align,
    fun j hj ↦ x8_keep (h.state j hj) ((s.blocks.same (hb _ (ownE_more (.head _))) le_rfl).part _ _ (by simp only; omega))⟩

/-- The weights are those of the half of the rows. -/
theorem Ent.eqr_size (he : Entry c) (h : Ent c r i g q rs xb σ' lines P d sp bytes pv m) : d.eqr.size = 2 ^ varAt c.a r := by
  have ht := h.act.turn
  obtain ⟨-, -, -, -, -, h6, -, -, h1, -, -, -, hn, -⟩ := he.pre
  rw [driverAt_eqr h6 (fun t ht ↦ ⟨(h1 t ht).2.2.1, (h1 t ht).2.2.2⟩) hn ht.words.lt ht.run, ProverAsm.Mle.eqTable_size, List.length_take]
  have hz : varAt c.a r ≤ c.a.zeta.length := by show c.a.n - 1 - r ≤ _; omega
  rw [Nat.min_eq_left hz]

/-- **The precondition of `message_small`**, at a state `m1` whose memory off the stack is the cut's, two words pushed; the result is at 704 of the frame. -/
theorem msg_pre {half : Nat} {one : Bool} {X : State} {s : Summand} {eqr : Array E} (he : Entry c) (H : HomeC c) (hSm : Sm + 3840 + 128 ≤ c.S) (hk : KeptC c (depth c.m0) σ' lines own m) (hi : i < 6) (htb : (P.tables, 6 * tableBytes) ∈ own)
    (hF : FormAt m.dmem (off (recOf P i) 56) (bufOf P i) s) (hbs : ∀ b ∈ (bufOf P i).blocks, b ∈ own) (hvo : (v, 192 * s.width) ∈ own) (hX : ∀ j < s.width, X8At m.dmem (off v (192 * j)) (X j)) (heq : EqrAt c P eqr m)
    (hqo : ∀ b ∈ [(P.eqr.1, 24 * P.eqr.2)].filter (fun r ↦ 0 < r.2), b ∈ own) (hsz : eqr.size = half) (h4 : half ≤ 4) {m1 : MachineData}
    (k1 : KeptC c (depth c.m0 + 24) σ' lines own m1) (same : ∀ q, ¬ scratchRet c.m0 c.S q → m1.dmem.get? q = m.dmem.get? q)
    (hdi : reg m1 .rdi = gf c.m0 704) (hsi : reg m1 .rsi = off (recOf P i) 56) (hdx : reg m1 .rdx = v) (hcx : reg m1 .rcx = BitVec.ofNat 64 s.width) (h8 : reg m1 .r8 = P.eqr.1)
    (h9 : reg m1 .r9 = BitVec.ofNat 64 half) (s1 : stackArg m1 1 = half) (s2 : stackArg m1 2 % 256 = if one then 1 else 0) (hpre : RtPre c.rt Sm σ' m1) (hrule : CallRule m1) :
    MessageSmallPre c.rt Sm σ' s X eqr.toList half one (fun p ↦ InRegions own p ∨ InRegions messageSmallRo p) m1 := by
  have hr0 := H.rsp
  have hd0 := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  have hwr := (own_live hk htb).2.1
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have b3 := (own_live hk hvo).2.1
  have hv56 := (own_live hk hvo).2.2.2.1
  unfold NoWrap at b3
  simp only at b3 hv56
  have hrt : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  have t2 : ∀ x, InRange (off (recOf P i) 56) 96 x → InRange P.tables (6 * tableBytes) x := fun x hx ↦ by
    have e : (off (recOf P i) 56).toNat = (recOf P i).toNat + 56 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hx
    exact (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
  have hro : ∀ x ∈ messageSmallRo, x ∈ inputs c ++ consts := fun x hx ↦ by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    rcases List.mem_append.mp hx with hx | hx
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_singleton.mp ht]
      exact List.mem_map.mpr ⟨(".LCPI357_0", reduceNibbles ++ reduceNibbles), by simp [tableRodata, tableConsts], rfl⟩
    · refine List.mem_append_right _ ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, List.mem_append_left _ (List.mem_of_mem_drop hu), rfl⟩, rfl⟩
  have hVt := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- The held blocks' bytes give the objects.
  have inp : ∀ dm : DataMem, (∀ b ∈ own, Same m.dmem dm b.1 b.2) → SummandAt dm (reg m1 .rsi) s ∧ (∀ j < s.width, X8At dm (off (reg m1 .rdx) (192 * j)) (X j)) ∧ Statement.Bus.EsAt dm (reg m1 .r8) eqr.toList := fun dm hs ↦ by
    have hF' : FormAt dm (off (recOf P i) 56) (bufOf P i) s := hF.keep (Same.of_range fun q hq ↦ by
      have := hs _ htb (q - P.tables).toNat (t2 q hq)
      rwa [eq_add_off] at this) fun b hb ↦ hs b (hbs b hb)
    rw [hsi, hdx, h8]
    refine ⟨⟨⟨_, hF'.lin.1.1, hF'.lin.2⟩, ⟨_, hF'.groups.1.1, fun g hg ↦ ⟨(hF'.rights g hg).1, _, (hF'.rights g hg).2.1.1, (hF'.rights g hg).2.2⟩⟩, ⟨_, hF'.used.1.1, hF'.used.2⟩, hF'.constant⟩, fun j hj ↦ x8_keep (hX j hj) ((hs _ hvo).part _ _ (by simp only; omega)), ?_⟩
    obtain ⟨-, e2, e3⟩ := heq
    refine es_keep e3 ((same_filter (l := [(P.eqr.1, 24 * P.eqr.2)]) (fun b hx ↦ hs b (hqo b hx)) (.head _)).head ?_)
    rw [Array.length_toList]
    exact Nat.mul_le_mul_left _ e2
  have same1 : ∀ b ∈ own, Same m.dmem m1.dmem b.1 b.2 := fun b hb ↦ Same.of_range fun q hq ↦ same q (hk.own_stk H hb hq)
  -- Addresses on the stack.
  have rs : (rspOf m1).toNat = (rspOf c.m0).toNat - (depth c.m0 + 24) := by rw [k1.rsp, H.sub (by omega)]
  have g1 : (gf c.m0 704).toNat = (rspOf c.m0).toNat - depth c.m0 + 704 := H.gf_nat (by omega)
  have g2 : (off (rspOf m1) 8).toNat = (rspOf c.m0).toNat - depth c.m0 - 16 := by rw [off, toNat_add_ofNat _ _ (by omega), rs]; omega
  have cs : (rspOf m1 - BitVec.ofNat 64 Sm).toNat = (rspOf m1).toNat - Sm := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have stk : ∀ q : BitVec 64, (rspOf c.m0).toNat - c.S ≤ q.toNat → q.toNat < (rspOf c.m0).toNat - 48 → (m1.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 := fun q h1 h2 ↦ by
    have hsc : scratchRet c.m0 c.S q := H.stkR.mpr (by omega)
    refine ⟨k1.mine_map H (.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩), fun hx ↦ k1.stk_rt H hsc (.inl hx), fun l hl j hj hx ↦ H.rt.2.2.2.2.2 l hl j hj (by rw [task_byte hx]; exact hsc)⟩
  have area : ∀ (a : BitVec 64) (n : Nat), (rspOf c.m0).toNat - depth c.m0 - 16 ≤ a.toNat → a.toNat + n ≤ (rspOf c.m0).toNat - 48 →
      Mapped m1.dmem a n ∧ OffStack m1 Sm a n ∧ (∀ j < n, ¬ σ'.own (off a j)) ∧ GotApart a n := fun a n h1 h2 ↦ by
    have nw : NoWrap a n := by unfold NoWrap; omega
    have e : ∀ j < n, (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj ↦ toNat_add_ofNat _ _ (by omega)
    refine ⟨fun j hj ↦ (stk _ (by rw [e j hj]; omega) (by rw [e j hj]; omega)).1, ⟨nw, ?_⟩, fun j hj ↦ (stk _ (by rw [off, e j hj]; omega) (by rw [off, e j hj]; omega)).2.1, fun l hl j hj hx ↦ ?_⟩
    · unfold Apart
      rw [cs, rs]
      omega
    · rw [inRange_iff nw] at hx
      refine (stk (gotAddr l + BitVec.ofNat 64 j) (by omega) (by omega)).2.2 l hl j hj ?_
      exact inRange_self Nat.one_pos
  obtain ⟨m2, o2, n2, a2⟩ := area (gf c.m0 704) 48 (by omega) (by omega)
  obtain ⟨m3, o3, n3, a3⟩ := area (off (rspOf m1) 8) 16 (by omega) (by omega)
  have hlen : eqr.toList.length = half := by rw [Array.length_toList, hsz]
  have hrc : (off (recOf P i) 56).toNat = (recOf P i).toNat + 56 := toNat_add_ofNat _ _ (by omega)
  refine ⟨hrule, hpre, by rw [hdi]; exact m2, inp _ same1, fun dm hdm ↦ inp dm fun b hb ↦ Same.of_range fun q hq ↦ (hdm q (.inl ⟨b, hb, hq⟩)).trans (same q (hk.own_stk H hb hq)), ?_, ?_, ?_, ?_, s1, h4, hlen.ge, s2, m3, ?_, ?_, ?_,
    fun _ hx ↦ .inr hx, ?_⟩
  · rw [hcx, ofNat_word (by omega)]
  · rw [hdx]; unfold NoWrap; omega
  · rw [hsi]; unfold NoWrap; omega
  · rw [h9, ofNat_word (by omega), hlen]
  · intro t ht
    rw [List.mem_singleton.mp ht]
    have htr : (".LCPI357_0", reduceNibbles ++ reduceNibbles) ∈ tableRodata := by simp [tableRodata, tableConsts]
    obtain ⟨b1, b2⟩ := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ htr).1
    have hm : ((Kraken.label! ".LCPI357_0").toBitVec, (reduceNibbles ++ reduceNibbles).length) ∈ inputs c ++ consts :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, htr, rfl⟩))))
    exact ⟨fun o ho ↦ ((he.ro_seen H k1 hm (Nat.succ_pos 31)).2 _ (inRange_lt' ho)).trans (b1 o ho), b2⟩
  · intro w hw'
    exact RoAt.vtablesAt (vs := tableVtables ++ fillEqVtables) H k1 (he.ro.sub fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))) hVt w (List.mem_append_left _ (List.mem_of_mem_drop hw'))
  · rw [hdi]
    refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨o2, n2, a2⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨o3, n3, a3⟩
    · rw [List.mem_singleton.mp hx]
      unfold Apart
      simp only
      omega
  · have out : ∀ p, ¬ scratchRet c.m0 c.S p → ¬ scratchRet m1 Sm p ∧ ¬ InRange (reg m1 .rdi) 48 p := fun p hp ↦ by
      refine ⟨fun hx ↦ hp (H.stkR.mpr ?_), fun hx ↦ hp (H.stkR.mpr ?_)⟩
      · unfold scratchRet at hx
        rw [inRange_iff (by rw [cs]; omega), cs, rs] at hx
        omega
      · rw [hdi, inRange_iff (by rw [g1]; omega), g1] at hx
        omega
    rintro p (⟨b, hb, hx⟩ | ⟨x, hx, hp⟩)
    · exact ⟨fun ho ↦ k1.own_rt hb hx (.inl ho), out p (k1.own_stk H hb hx)⟩
    · obtain ⟨-, -, f1, -, -, f2⟩ := he.ro.now H k1 ⟨x, hro x hx, hp⟩
      exact ⟨f1, out p f2⟩

/-- **A call of `message_small`**, two words pushed, to its return with the message at 704 of the frame, or to a refused allocation in it. -/
theorem msg_step {half : Nat} {one : Bool} {X : State} {s : Summand} {eqr : List E} {inputs : BitVec 64 → Prop} {s0 st1 : MachineState} {Q : MachineState → Prop} (H : HomeC c) (hms : SmallMsg c.rt Sm) (hSm : Sm + 3840 + 128 ≤ c.S)
    (k1 : KeptC c (depth c.m0 + 24) σ' lines own st1.data) (hpc : st1.pc = Kraken.label! messageSmallLabel) (hdi : reg st1.data .rdi = gf c.m0 704)
    (hpre : RtPre c.rt Sm σ' st1.data → CallRule st1.data → MessageSmallPre c.rt Sm σ' s X eqr half one inputs st1.data) (r1 : Reaches s0 st1)
    (cont : ∀ (st2 : MachineState) (σ2 : RtState), KeptC c (depth c.m0 + 16) σ2 lines own st2.data → Stay c [(704, 752)] own st1.data st2.data → (∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q) →
      Statement.Bus.EsAt st2.data.dmem (gf c.m0 704) [(messageSmall s X eqr.toArray half one).1, (messageSmall s X eqr.toArray half one).2] → st2.pc = retOf st1.data → Reaches s0 st2 →
      Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TableRefused k s0 st) st2) : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TableRefused k s0 st) st1 := by
  have hr0 := H.rsp
  have hd0 := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  refine pushed_step (L := [(704, 752)]) (E := fun st ↦ AtStop st ∧ AllocStop st) (Q := MessageSmallPost c.rt Sm σ' s X eqr half one st1.data)
    H (by show Sm + 3840 + 128 ≤ c.S; omega) k1 (fun h1 h2 ↦ ?_) (fun st' q2 hst ↦ .done _ (.inr (refused_sub msg_site r1 hpc q2 ?_))) fun st2 r2 hpc2 hpost ↦ ?_
  · have := hms σ' _ _ _ _ _ _ st1.data (hpre h1 h2)
    rw [show (⟨st1.data, Kraken.label! messageSmallLabel⟩ : MachineState) = st1 by cases st1; exact congrArg _ hpc.symm] at this
    exact this
  · exact hst.2.elim (fun hx ↦ .of_alloc hx) fun hx ↦ .of_raw hx.1 hx.2
  obtain ⟨σ2, hrt, hgift, hlive, hval, hh, hdf⟩ := hpost
  rw [hdi] at hrt hval
  have n1 : (gf c.m0 704).toNat = (rspOf c.m0).toNat - depth c.m0 + 704 := H.gf_nat (by omega)
  refine ⟨σ2, _, hrt, hh, hdf, hgift, hlive, fun q hq ↦ ?_, fun k2 sv f2 o2 w2 ↦ cont st2 σ2 k2 ⟨sv .rbp rfl, f2, o2, w2⟩ sv hval hpc2 (r1.trans r2)⟩
  rw [inRange_iff (by rw [n1]; omega), n1] at hq
  have e0 : (gf c.m0 (q.toNat - ((rspOf c.m0).toNat - depth c.m0))).toNat = (rspOf c.m0).toNat - depth c.m0 + (q.toNat - ((rspOf c.m0).toNat - depth c.m0)) := H.gf_nat (by omega)
  exact ⟨q.toNat - ((rspOf c.m0).toNat - depth c.m0), by show _ < 3840; omega, BitVec.eq_of_toNat_eq (by rw [e0]; omega), _, .head _, by simp only; omega, by simp only; omega⟩

end

end

#guard_axioms msg_pre
#guard_axioms msg_step

end ProverAsm.Bus.X64.Table.Prove.Msg
