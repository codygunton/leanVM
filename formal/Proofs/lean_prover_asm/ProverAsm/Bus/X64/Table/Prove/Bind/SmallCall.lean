module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Ready
public import ProverAsm.Bus.X64.Table.Small.Spec
import ProverAsm.Bus.X64.Table.Prove.Bind.FoldWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FoldWalks
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.BodyKit.Pushed
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: `message_small` after a small fold (4135 to 4560)

- `SmallAt`: fewer than sixteen rows a half, the state folded, the arguments in their registers. `SmallMsg`: what the call takes of `message_small`, its stops refused allocations. `small_msg`: it, from the placed codes.
- `message`: the call, with two arguments on the stack, to `Folded`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **`message_small`'s contract with `Sm` bytes of stack**, its stops refused allocations. -/
def SmallMsg [Host] (rt : Runtime) (Sm : Nat) : Prop := ∀ (σ : RtState) (s : Summand) (state : State) (eqr : List E) (half : Nat) (one : Bool) (inputs : BitVec 64 → Prop),
  SpecOrStopIn AllocStop (Kraken.label! messageSmallLabel) (MessageSmallPre rt Sm σ s state eqr half one inputs) (MessageSmallPost rt Sm σ s state eqr half one)

/-- **Before `message_small`**: the state of table `i`, in the buffer `v`, is folded; it has one vector a column. -/
structure SmallAt [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a (r + 1)) { weighted c r i d rk with state := some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv m
  regs : Regs i P m
  pos : 0 < varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  few : varAt c.a r < 4
  buf : (bufOf P i).state = some v
  rdx : reg m .rdx = v.1
  rcx : reg m .rcx = BitVec.ofNat 64 (tabOf c.a r i d).form.width
  r8 : reg m .r8 = P.eqr.1
  r9 : reg m .r9 = BitVec.ofNat 64 (2 ^ varAt c.a r / 2)
  one : (reg m .r13).setWidth 8 = if oneOf c r then 1#8 else 0#8

end

public section

/-- **`message_small` from the placed codes.** -/
theorem small_msg [Host] {rt : Runtime} {Sr Sm k kf ka kb kc : Nat} (hp : Placed ProverX64V3Clmul.Bus.TableSumcheckMessageSmall.code k) (hf : Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure0.code kf) (ha : Placed ProverX64V3Clmul.Bus.Closure2Closure0.code ka) (hb : Placed ProverX64V3Clmul.Bus.Closure3Closure0.code kb)
    (hc : Placed ProverX64V3Clmul.Bus.MessageSmallClosure4.code kc) (hM : MallocSpec rt Sr) (hA : PosixMemalignSpec rt Sr) (hF : FreeSpec rt Sr) (hSr : Sr + 1440 ≤ Sm) (hS : 1728 ≤ Sm) : SmallMsg rt Sm :=
  Small.message_small_stop hp hf ha hb hc hM hA hF hSr hS

end

theorem small_site : (callsIn tableCode 0 tableCode.length).contains (4142, some messageSmallLabel) = true := by set_option maxRecDepth 100000 in decide +kernel

theorem small_label : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains messageSmallLabel = true :=
  List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, List.contains_iff_mem.mp small_site, rfl⟩, by decide +kernel⟩)

/-- The form of a `Table` as the callee's contract says it. -/
theorem summand_at {d : DataMem} {p : BitVec 64} {b : TableBufs} {s : Summand} (h : FormAt d p b s) : SummandAt d p s :=
  ⟨⟨_, h.lin.1.1, h.lin.2⟩, ⟨_, h.groups.1.1, fun g hg ↦ ⟨(h.rights g hg).1, _, (h.rights g hg).2.1.1, (h.rights g hg).2.2⟩⟩, ⟨_, h.used.1.1, h.used.2⟩, h.constant⟩

/-- The argument `at_one`, a byte. -/
theorem one_arg (x : BitVec 64) : ((UnOp.zext .W8).apply .W32 x).toNat % 256 = (x.setWidth 8).toNat := by
  have h : (UnOp.zext .W8).apply .W32 x = (x.setWidth 8).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [UnOp.apply, ext, low, Width.bits]
  rw [h, BitVec.toNat_setWidth]
  have := (x.setWidth 8).isLt
  omega

section
variable [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData} {X : State} {v : BitVec 64 × Nat}

/-- **The callee's precondition**, at a state `m1` whose memory off the stack is the cut's. `a1` is RSP there, `24` bytes below the body's. -/
theorem small_pre {Sm : Nat} (he : Entry c) (H : HomeC c) (hSm : Sm + 3840 + 128 ≤ c.S) (h : SmallAt c r i X v σ' lines P d rk sp bytes pv m) {m1 : MachineData}
    (k1 : KeptC c (depth c.m0 + 24) σ' lines (P.blocks c.a.n ++ pv.block 1) m1) (same : ∀ q, ¬ scratchRet c.m0 c.S q → m1.dmem.get? q = m.dmem.get? q)
    (hdi : reg m1 .rdi = gf c.m0 1152) (hsi : reg m1 .rsi = off (recOf P i) 56) (hdx : reg m1 .rdx = v.1) (hcx : reg m1 .rcx = BitVec.ofNat 64 (tabOf c.a r i d).form.width) (h8 : reg m1 .r8 = P.eqr.1)
    (h9 : reg m1 .r9 = BitVec.ofNat 64 (2 ^ varAt c.a r / 2)) (s1 : stackArg m1 1 = 2 ^ varAt c.a r / 2) (s2 : stackArg m1 2 % 256 = if oneOf c r then 1 else 0) (hpre : RtPre c.rt Sm σ' m1) (hrule : CallRule m1) :
    MessageSmallPre c.rt Sm σ' (tabOf c.a r i d).form (foldOf c r i d rk X).1 (shrinkEqHigh d.eqr).toList (2 ^ varAt c.a r / 2) (oneOf c r)
      (fun p ↦ InRegions (P.blocks c.a.n ++ pv.block 1) p ∨ InRegions messageSmallRo p) m1 := by
  have hk := h.held.keptC H
  have hr0 := H.rsp
  have hd0 := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  obtain ⟨hT, hbl⟩ := h.held.table he
  obtain ⟨-, hsz, -⟩ := he.active h.held.words.lt h.held.run h.held.lt
  obtain ⟨t1, t2⟩ := h.held.rec_seen H
  have hib : i < P.bufs.length := hbl.symm ▸ h.held.lt
  have hst := hT.state
  rw [h.buf] at hst
  obtain ⟨b1, -, b3, b4⟩ : StateAt m.dmem (off (recOf P i) 152) (tabOf c.a r i d).form.width (rowsAt c.a (r + 1)) (some v) (some (foldOf c r i d rk X).1) := hst
  have hvec : stateVecs (tabOf c.a r i d).form.width (rowsAt c.a (r + 1)) = (tabOf c.a r i d).form.width := by
    have hv : varAt c.a (r + 1) + 1 = varAt c.a r := by have := h.pos; unfold varAt at this ⊢; omega
    unfold stateVecs rowsAt
    rw [hv]
    have : 2 ^ varAt c.a r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by have := h.few; omega)
    rw [show max 1 (2 ^ varAt c.a r / 8) = 1 by omega, Nat.one_mul]
  rw [hvec] at b1 b4
  have hw := b1.le
  unfold NoWrap at b3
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
  have inp : ∀ dm : DataMem, (∀ b ∈ P.blocks c.a.n ++ pv.block 1, Same m.dmem dm b.1 b.2) → SummandAt dm (reg m1 .rsi) (tabOf c.a r i d).form ∧
      (∀ j < (tabOf c.a r i d).form.width, X8At dm (off (reg m1 .rdx) (192 * j)) ((foldOf c r i d rk X).1 j)) ∧ Statement.Bus.EsAt dm (reg m1 .r8) (shrinkEqHigh d.eqr).toList := fun dm hs ↦ by
    have hrec : Same m.dmem dm (recOf P i) tableBytes := Same.of_range fun q hq ↦ by
      obtain ⟨b, hb, hx⟩ := (t2 q hq).2
      have := hs b hb (q - b.1).toNat hx
      rwa [eq_add_off] at this
    have hT' := hT.keep hrec fun b hb ↦ hs b (bufs_mem hib hb)
    rw [hsi, hdx, h8]
    refine ⟨summand_at hT'.form, fun j hj ↦ x8_keep (b4 j hj) (Same.part (n := 192 * v.2) ?_ _ _ (by omega)), ?_⟩
    · exact hs (v.1, 192 * v.2) (bufs_mem hib (state_mem h.buf (by omega)))
    · obtain ⟨-, e2, e3⟩ := h.held.rounds.eqr
      refine es_keep e3 ((same_filter (l := [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)]) (fun b hx ↦ hs b (List.mem_append_left _ (List.mem_append_right _ hx))) (.head _)).head ?_)
      rw [Array.length_toList]
      exact Nat.mul_le_mul_left _ e2
  have same1 : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, Same m.dmem m1.dmem b.1 b.2 := fun b hb ↦ Same.of_range fun q hq ↦ same q (hk.own_stk H hb hq)
  -- Addresses on the stack.
  have rs : (rspOf m1).toNat = (rspOf c.m0).toNat - (depth c.m0 + 24) := by rw [k1.rsp, H.sub (by omega)]
  have g1 : (gf c.m0 1152).toNat = (rspOf c.m0).toNat - depth c.m0 + 1152 := H.gf_nat (by omega)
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
  obtain ⟨m2, o2, n2, a2⟩ := area (gf c.m0 1152) 48 (by omega) (by omega)
  obtain ⟨m3, o3, n3, a3⟩ := area (off (rspOf m1) 8) 16 (by omega) (by omega)
  have half4 : 2 ^ varAt c.a r / 2 ≤ 4 := by
    have : 2 ^ varAt c.a r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by have := h.few; omega)
    omega
  have hlen : (shrinkEqHigh d.eqr).toList.length = 2 ^ varAt c.a r / 2 := by rw [Array.length_toList, hsz]
  have hwr := t1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have hrc : (off (recOf P i) 56).toNat = (recOf P i).toNat + 56 := toNat_add_ofNat _ _ (by omega)
  refine ⟨hrule, hpre, by rw [hdi]; exact m2, inp _ same1, fun dm hdm ↦ inp dm fun b hb ↦ Same.of_range fun q hq ↦ (hdm q (.inl ⟨b, hb, hq⟩)).trans (same q (hk.own_stk H hb hq)), ?_, ?_, ?_, ?_, s1, half4, hlen.ge, s2, m3, ?_, ?_, ?_,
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

/-- **The call of `message_small`.** -/
public theorem message {Sm : Nat} (he : Entry c) (hp : Placed tableCode k) (hms : SmallMsg c.rt Sm) (hSm : Sm + 3840 + 128 ≤ c.S) (hS : 4016 ≤ c.S) :
    Stretch k 4135 (SmallAt c r i X v σ' lines P d rk sp bytes pv) (At k 4560 fun m ↦ ∃ σ'', Folded c r i X σ'' lines P d rk sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.held.keptC H
  have hr0 := H.rsp
  have hd0 := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  have hhalf := he.half_lt r
  let H2 : BitVec 64 := BitVec.ofNat 64 (2 ^ varAt c.a r / 2)
  let vs : List (BitVec 64) := [rspOf c.m0 - 8#64, recOf P i, off P.tables (tableBytes * 6), reg m .r13, H2, v.1, BitVec.ofNat 64 (tabOf c.a r i d).form.width, P.eqr.1, H2]
  let g : Nat → BitVec 64 := @ghosts (wide area) c.m0 vs
  have hrs : smallT.regions g = @frameReg (wide area) c.m0 :: [] := rfl
  have base : ∀ dm : MachineData, (smallT.envAt k g dm).base 0 = (@frameReg (wide area) c.m0).1 := fun _ ↦ rfl
  have hH2 : H2.toNat = 2 ^ varAt c.a r / 2 := ofNat_word (by omega)
  refine pushed_walk (st := ⟨m, _⟩) H (by show 3840 + 176 ≤ c.S; omega) hk hp wSmall hrs rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, rfl, rfl, rfl⟩ rfl (Reaches.refl _) (by decide +kernel) (by decide +kernel) fun st1 hl r1 k1 f1 same1 ↦ ?_
  · refine mem_of_allOf (l := smallT.regs) (P := fun p : Reg64 × Sym ↦ reg m p.1 = p.2.eval (smallT.envAt k g m)) ⟨?_, h.held.rounds.body.rbp, h.regs.r14, h.regs.r15, h.regs.r12, rfl, h.rdx, h.rcx, h.r8, h.r9, trivial⟩ hp
    exact (hk.rsp.trans H.gf0.symm).trans (wide_base H 0).symm
  · rw [List.mem_singleton.mp hw]
    show ByteWord m.dmem ((@frameReg (wide area) c.m0).1 + BitVec.ofNat 64 (2176 + 72)) 8 H2
    rw [wide_base H 2176]
    exact .ofNat h.held.bind.next
  have hsp1 : rspOf st1.data = (@frameReg (wide area) c.m0).1 + BitVec.ofNat 64 48 := hl.1.regs .rsp (.ptr 0 48) (by decide +kernel)
  have hreg : (smallT.regions g)[0]? = some (@frameReg (wide area) c.m0) := by rw [hrs]; rfl
  have arg : ∀ (j o : Nat) (w : Sym), 48 + 8 * j = o → hasWord smallT wSmall.S0 0 o w = true → stackArg st1.data j = (w.eval (smallT.envAt k g m)).toNat := fun j o w e hx ↦ by
    have := (leaf_word hl.1 hx hreg).2
    unfold stackArg
    rw [off, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, e]
    exact this
  have hone : stackArg st1.data 2 % 256 = if oneOf c r then 1 else 0 := by
    rw [arg 2 64 (.un (.zext .W8) .W32 (.var 21)) rfl (by decide +kernel)]
    refine (one_arg (reg m .r13)).trans ?_
    rw [h.one]
    split <;> rfl
  have hdi : reg st1.data .rdi = gf c.m0 1152 := (hl.1.regs .rdi (.ptr 0 1224) (by decide +kernel)).trans (wide_base H 1152)
  have hsi : reg st1.data .rsi = off (recOf P i) 56 := (hl.1.regs .rsi (.bin .add .W64 (.var 19) (.lit 56)) (by decide +kernel)).trans (add64 _ _)
  have hret : retOf st1.data = Host.addrOf (k + 4143) := hl.2.2.2
  refine pushed_step (L := [(1152, 1200)]) (E := fun st ↦ AtStop st ∧ AllocStop st) (Q := MessageSmallPost c.rt Sm σ' (tabOf c.a r i d).form (foldOf c r i d rk X).1 (shrinkEqHigh d.eqr).toList (2 ^ varAt c.a r / 2) (oneOf c r) st1.data)
    H (by show Sm + 3840 + 128 ≤ c.S; omega) k1 (fun hpre hrule ↦ ?_) (fun st' q2 hst ↦ .done _ (.inr (refused_sub small_label r1 hl.2.2.1 q2 ?_))) fun st2 r2 hpc2 hpost ↦ ?_
  · have hP := small_pre he H hSm h k1 same1 hdi hsi (hl.1.regs .rdx (.var 23) (by decide +kernel)) (hl.1.regs .rcx (.var 24) (by decide +kernel)) (hl.1.regs .r8 (.var 25) (by decide +kernel)) (hl.1.regs .r9 (.var 26) (by decide +kernel))
      ((arg 1 56 (.var 22) rfl (by decide +kernel)).trans hH2) hone hpre hrule
    have := hms σ' _ _ _ _ _ _ st1.data hP
    rw [show (⟨st1.data, Kraken.label! messageSmallLabel⟩ : MachineState) = st1 by cases st1; exact congrArg _ hl.2.2.1.symm] at this
    exact this
  · exact hst.2.1.elim (fun hx ↦ .of_alloc hx hst.2.2) fun hx ↦ .of_raw hx.1 hx.2 hst.2.2
  obtain ⟨σ2, hrt, hgift, hlive, hval, hh, hdf⟩ := hpost
  rw [hdi] at hrt hval
  have n1 : (gf c.m0 1152).toNat = (rspOf c.m0).toNat - depth c.m0 + 1152 := H.gf_nat (by omega)
  refine ⟨σ2, _, hrt, hh, hdf, hgift, hlive, fun q hq ↦ ?_, fun k2 sv f2 o2 w2 ↦ ?_⟩
  · rw [inRange_iff (by rw [n1]; omega), n1] at hq
    have e0 : (gf c.m0 (q.toNat - ((rspOf c.m0).toNat - depth c.m0))).toNat = (rspOf c.m0).toNat - depth c.m0 + (q.toNat - ((rspOf c.m0).toNat - depth c.m0)) := H.gf_nat (by omega)
    exact ⟨q.toNat - ((rspOf c.m0).toNat - depth c.m0), by show _ < 3840; omega, BitVec.eq_of_toNat_eq (by rw [e0]; omega), _, .head _, by simp only; omega, by simp only; omega⟩
  -- Back, with the two words still pushed.
  have kd : KeptC c (depth c.m0) σ2 lines (P.blocks c.a.n ++ pv.block 1) { st2.data with regs := st2.data.regs.set64 .rsp (rspOf c.m0 - BitVec.ofNat 64 (depth c.m0)) } :=
    k2.congr H (by omega) (by show (st2.data.regs.set64 .rsp _).get64 .rsp = _; exact get64_set64_self _ _ _) rfl fun _ ↦ rfl
  have rv : ∀ q w, calleeSaved q = true → wSmall.S0.reg q = some w → reg st2.data q = w.eval (smallT.envAt k g m) := fun q w hq hx ↦ (sv q hq).trans (hl.1.regs q w hx)
  have hrs2 : smallBackT.regions (gh c [recOf P i, off P.tables (tableBytes * 6)]) = frameReg c.m0 :: [] := rfl
  have hsp2 : rspOf st2.data = (frameReg c.m0).1 + BitVec.ofInt 64 (-8) := by
    rw [k2.rsp]
    show _ = rspOf c.m0 - BitVec.ofNat 64 (depth c.m0 + 8) + _
    rw [BitVec.ofNat_add, BitVec.ofNat_add, show BitVec.ofInt 64 (-8) = -(8#64) by decide, show BitVec.ofNat 64 16 = 8#64 + 8#64 by decide]
    ring
  refine tmpl_walk H k2 hp wSmallBack hrs2 (fun _ h ↦ by cases h) trivial (hpc2.trans hret) (fun p hp ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial⟩
    (r1.trans r2) ⟨fun st3 hl3 r3 ↦ .done _ (.inl ⟨hl3.2.2, σ2, ?_⟩), trivial⟩
  · refine mem_of_allOf (l := smallBackT.regs) (P := fun p : Reg64 × Sym ↦ reg st2.data p.1 = p.2.eval (smallBackT.envAt k (gh c [recOf P i, off P.tables (tableBytes * 6)]) st2.data)) ⟨hsp2, rv .rbp (.var 18) rfl (by decide +kernel),
      rv .r14 (.lit 10293942005418276) rfl (by decide +kernel), rv .r15 (.var 19) rfl (by decide +kernel), rv .r12 (.var 20) rfl (by decide +kernel), trivial⟩ hp
  have hsp3 : rspOf st3.data = rspOf c.m0 - BitVec.ofNat 64 (depth c.m0) := (hl3.1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans ((frame_ptr H hrs2 (st := st2) (k := k) 0).trans H.gf0)
  obtain ⟨k3, f3, s3⟩ := leaf_keep H kd (env := smallBackT.envAt k (gh c [recOf P i, off P.tables (tableBytes * 6)]) st2.data) rfl rfl (tmpl_wf H k2 hrs2 (fun _ h ↦ by cases h) trivial) rfl hl3.1 hsp3 (lim := []) (by decide +kernel) fun _ h ↦ by cases h
  have hbp3 : reg st3.data .rbp = reg m .rbp := (hl3.1.regs .rbp (.var 18) (by decide +kernel)).trans h.held.rounds.body.rbp.symm
  have off3 : ∀ q, ¬ scratchRet c.m0 c.S q → st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hq ↦ s3 q hq fun _ h ↦ by cases h
  have s : Stay c [(1152, 1200)] (P.blocks c.a.n ++ pv.block 1) m st3.data :=
    ⟨hbp3, (f1.trans f2).trans f3, fun b hb q hq ↦ (off3 q (hk.own_stk H hb hq)).trans ((o2 b hb q hq).trans (same1 q (hk.own_stk H hb hq))), fun q hq ↦ by
      have hns : ¬ scratchRet c.m0 c.S q := fun hx ↦ H.stk_blocks hx (inl_reg hq)
      exact (off3 q hns).trans ((w2 q hq).trans (same1 q hns))⟩
  have hfold : (foldOf c r i d rk X).2 = messageSmall (tabOf c.a r i d).form (foldOf c r i d rk X).1 (shrinkEqHigh d.eqr) (2 ^ varAt c.a r / 2) (oneOf c r) := by
    have hlt : 2 ^ varAt c.a r < 16 := by
      have : 2 ^ varAt c.a r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by have := h.few; omega)
      omega
    simp only [foldOf, foldAndMessage, hlt, ite_true]
  have hval3 := es_keep hval (d' := st3.data.dmem) fun j hj ↦ by
    have hj : j < 48 := hj
    have := f3.byte (o := 1152) (n := 48) (i := j) rfl (by decide) hj
    exact this
  have z0 : off (gf c.m0 1152) (24 * 0) = gf c.m0 1152 := BitVec.add_zero _
  refine ⟨?_, ⟨hl3.1.regs _ (.lit 10293942005418276) (by decide +kernel), hl3.1.regs _ (.var 19) (by decide +kernel), hl3.1.regs _ (.var 20) (by decide +kernel)⟩, h.pos, h.active, h.state, ?_, ?_⟩
  · refine h.held.touch he H (.of_stay s fun _ h ↦ h) k3 hk ((h.held.table he).1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ s.blocks.same (bufs_mem ((h.held.table he).2.symm ▸ h.held.lt) hb) le_rfl) (by decide)
    obtain ⟨b, hb, hx⟩ := ((h.held.rec_seen H).2 q hq).2
    exact s.blocks b hb q hx
  · have := ProverAsm.Bus.X64.Table.Prove.Send.es_at hval3 (j := 0) rfl
    rw [z0] at this
    rw [hfold]
    exact this
  · have := ProverAsm.Bus.X64.Table.Prove.Send.es_at hval3 (j := 1) rfl
    rw [show off (gf c.m0 1152) (24 * 1) = gf c.m0 1176 from (gf_add c.m0 1152 24).symm] at this
    rw [hfold]
    exact this

end

#guard_axioms small_msg
#guard_axioms message

end ProverAsm.Bus.X64.Table.Prove.Bind
