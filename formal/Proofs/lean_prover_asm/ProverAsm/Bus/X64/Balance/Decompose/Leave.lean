module

public import ProverAsm.Bus.X64.Balance.ReenterCut
public import ProverAsm.Bus.X64.Balance.Decompose.KCall
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# From the sides' loop back to the function's cuts

The walks of the sides' loop start at a cut that is an entry (`Body.enter`, `countRt`): all held blocks but the `ProverState`'s count as the runtime's. `Body.loopBack`: at a cut of the loop the function's `Body` and transcript hold
again. The held blocks are the `ProverState`'s, the loop's own (`B`) and those of the parts before (`liveB`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (InBlk Blocks Below inBlk_of blk_byte)
open ProverAsm.Bus.X64.Balance.Decompose (liveGhosts liveN widen DecLive DecTranscript DecAvoid Since LoopG Origin nodup_of_apart)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **The blocks of the parts before that the loop keeps**: the count side's weights, `w`, `public`, the layouts' offsets and the point. -/
def liveB (a : BalanceArgs) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := liveGhosts.map fun j ↦ (g j, liveN a g j)

/-- A cut with the words that each cut after the prologue keeps. -/
def cBase : Cut2 := { c0 with regs := [(.rsp, .ptr 0 8)], words := baseW }

end

public section

theorem liveGhosts_still : ∀ j ∈ liveGhosts, LoopG j := by unfold LoopG; decide

theorem pushW_mem : ∀ t < 56, ∃ w ∈ pushW, w.r = 0 ∧ w.off ≤ 2416 + t ∧ 2416 + t < w.off + w.n ∧ ∃ j < 18, w.v = .var j := by decide +kernel

section
variable [Host] {k : Nat} {c : Call} {σ1 σ : RtState} {lines : Nat → BitVec 64 × Nat} {R B : List (BitVec 64 × Nat)} {m1 : MachineData} {st : MachineState} {pv : VecHdr} {sp sp' : Sponge} {bytes bytes' : List UInt8} {C : Cut2}
  {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {o : Origin} {rel : Option (BitVec 64 → Prop)}

/-- **The pushed registers and the return address** at a cut of the loop are as at the cut that it was entered at. -/
theorem Body.pushes_same (hE : AtEntry c) (h1 : Body c σ1 lines (psBlocks c pv ++ R) 0 m1) (hs1 : Sent c pv sp bytes σ1 m1) (hS : fsz ≤ c.S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k (here c.m0 m1) fsz Out H C P g st rel) (hrs : C.rs[0]? = some (17, fsz + 72)) (hw : ∀ w ∈ pushW, w ∈ C.words) {t : Nat} (ht : t < 56) :
    st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (2416 + t)) = m1.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (2416 + t)) := by
  let st1 : MachineState := ⟨m1, Host.addrOf (k + cBase.i)⟩
  have hA1 := Body.atCut (k := k) (st := st1) (C := cBase) (W := []) (rel := rel) (g := startG (here c.m0 m1)) (P := fun _ _ ↦ True) hE h1 hs1 (Counts.all h1) hS (fun _ _ ↦ rfl) (fun _ h ↦ absurd h List.not_mem_nil) rfl rfl rfl
    (fun p hp ↦ by
      obtain rfl : p = (.rsp, .ptr 0 8) := List.mem_singleton.mp hp
      exact Body.rsp_at (st := st1) h1 (C := cBase) rfl (startG_low (by decide)))
    (List.append_nil _).symm rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) trivial
  obtain ⟨w, hwm, hr, h2, h3, j, hj, hv⟩ := pushW_mem t ht
  have k1 := hA.m.known w (hw w hwm) (2416 + t - w.off) (by omega)
  have k2 := hA1.m.known w (List.mem_append_right _ hwm) (2416 + t - w.off) (by omega)
  have b1 : (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    show ((C.regions g)[0]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs]
    show g 17 = _
    rw [show rspOf c.m0 = rspOf (here c.m0 m1) from rfl, ← hA.fixed.base]
    bv_omega
  have b2 : (cBase.envAt k (startG (here c.m0 m1)) m1).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    show startG (here c.m0 m1) 17 = _
    exact startG_low (by decide)
  have e : g j = startG (here c.m0 m1) j := by
    have f1 := hA.fixed
    have f2 := hA1.fixed
    rcases (by omega : j < 16 ∨ j = 16 ∨ j = 17) with h | rfl | rfl
    · obtain ⟨r, rfl⟩ : ∃ r : Reg64, r.idx = j := by
        interval_cases j
        exacts [⟨.rax, rfl⟩, ⟨.rbx, rfl⟩, ⟨.rcx, rfl⟩, ⟨.rdx, rfl⟩, ⟨.rsi, rfl⟩, ⟨.rdi, rfl⟩, ⟨.rsp, rfl⟩, ⟨.rbp, rfl⟩, ⟨.r8, rfl⟩, ⟨.r9, rfl⟩, ⟨.r10, rfl⟩, ⟨.r11, rfl⟩, ⟨.r12, rfl⟩, ⟨.r13, rfl⟩, ⟨.r14, rfl⟩, ⟨.r15, rfl⟩]
      exact (f1.regs r).trans (f2.regs r).symm
    · exact f1.ret.trans f2.ret.symm
    · exact (BitVec.add_left_inj _).mp (f1.base.trans f2.base.symm)
  rw [hr, show w.off + (2416 + t - w.off) = 2416 + t by omega, hv] at k1 k2
  rw [b1] at k1
  rw [show (cBase.envAt k (startG (here c.m0 m1)) st1.data).base 0 = _ from b2] at k2
  refine k1.trans (Eq.trans ?_ k2.symm)
  show some (Sym.byteOf (g j) _) = some (Sym.byteOf (startG (here c.m0 m1) j) _)
  rw [e]

set_option quotPrecheck false in
/-- The arguments at the cut that the loop was entered at. -/
local notation "a1" => sentArgs c.a pv sp bytes

set_option quotPrecheck false in
/-- The runtime's state there. -/
local notation "σ01" => countRt R σ1

/-- **The function's `Body` at a cut of the loop.** The loop was entered at `m1`; its blocks are `B`. -/
theorem Body.loopBack (hE : AtEntry c) (h1 : Body c σ1 lines (psBlocks c pv ++ R) 0 m1) (hs1 : Sent c pv sp bytes σ1 m1) (hS : fsz ≤ c.S)
    (hA : At2 k (here c.m0 m1) fsz (Quiet σ01 c.S a1 (here c.m0 m1)) (Hp σ01 (here c.m0 m1)) C P g st rel) (hrs : C.rs[0]? = some (17, fsz + 72)) (hrs1 : C.rs[1]? = some (5, 120)) (hw : ∀ w ∈ pushW, w ∈ C.words) (hd : C.dirty = dirtyF) (hr : C.S.reg .rsp = some (.ptr 0 8))
    (hdf : st.data.df = false) (hrt : ProverAsm.Bus.X64.RtAt c.rt (widen a1 σ01) (here c.m0 m1) σ st.data) (hk : Since a1 σ01 (here c.m0 m1) σ st.data) (hL : DecLive a1 (widen a1 σ01) (here c.m0 m1) σ g st.data) (hB : Blocks (widen a1 σ01) (here c.m0 m1) σ st.data B)
    {w zeta : List E} (hT : DecTranscript a1 o c.S σ01 (here c.m0 m1) sp' bytes' σ g st.data fun p ↦ InBlk B p ∨ DecAvoid a1 w zeta g p) (hWf : ∀ j ∈ liveGhosts, ¬ InBlk B (g j)) (ho : o.proof = c.a.ps.proof) (h30 : g 30 = balancePs c.m0)
    (hinj : ∀ i ∈ liveGhosts, ∀ j ∈ liveGhosts, o.ghosts i = o.ghosts j → i = j) :
    ∃ pv', Body c σ lines (psBlocks c pv' ++ (B ++ liveB c.a g)) 0 st.data ∧ Sent c pv' sp' bytes' σ st.data := by
  have H := hE.home
  have hS' : 2464 ≤ c.S := hS
  have hr1 := H.rsp
  have hla1 := h1.call.la
  have hla : LiveApart σ st.data.dmem := hrt.2.1.1
  obtain ⟨pv', hps, hgr, hpb, hpr, hst⟩ := hT
  rw [h30] at hps hpr
  rw [ho] at hps
  have hpb1 : ∀ b ∈ (a1).ps.proofBlock, b ∈ psBlocks c pv ++ R := fun b hb ↦ List.mem_append_left _ (by rw [psBlocks_eq]; exact List.mem_append_left _ hb)
  -- where the loop's blocks come from
  have src : ∀ q, (widen a1 σ01).own q → σ1.own q ∨ InRegions (psBlocks c pv ++ R) q := fun q hq ↦ by
    rcases hq with (hq | ⟨b, hb, hq⟩) | ⟨b, hb, hq⟩
    · exact .inl hq
    · exact .inr ⟨b, List.mem_append_right _ hb, hq⟩
    · exact .inr ⟨b, hpb1 b hb, hq⟩
  have srcU : ∀ q, (widen a1 σ01).own q ∨ Unm (here c.m0 m1) q → σ1.own q ∨ (m1.dmem.get? q).isNone ∨ InRegions (psBlocks c pv ++ R) q := fun q hq ↦
    hq.elim (fun hq ↦ (src q hq).imp_right .inr) fun hq ↦ .inr (.inl hq)
  -- a block from there that was live is one that was held
  have old : ∀ b ∈ σ1.live, (∀ q, InRange b.1 b.2 q → (widen a1 σ01).own q ∨ Unm (here c.m0 m1) q) → b ∈ psBlocks c pv ++ R := fun b hb hq ↦ by
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_lt' (hla1.2.2 b hb).2.2.2.2.1
    have hb' := live_byte hla1 hb hin
    rcases srcU _ (hq _ hin) with h | h | ⟨r, hr, hx⟩
    · exact absurd h hb'.2
    · exact absurd h (not_none_of_some hb'.1)
    · exact live_eq hla1 hb (h1.call.own.live r hr) hin hx ▸ hr
  have newR : ∀ b : BitVec 64 × Nat, NewBlk (widen a1 σ01) (here c.m0 m1) σ st.data b.1 b.2 → ∀ q, InRange b.1 b.2 q → (widen a1 σ01).own q ∨ Unm (here c.m0 m1) q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    exact (hb.2.2 i hi).1
  -- the blocks held now
  have hps' : psBlocks c pv' = pv'.block 1 ++ psRest c := psBlocks_eq c pv'
  have hpsl : ∀ b ∈ psBlocks c pv', b ∈ σ.live := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps
  have hown : ∀ b ∈ psBlocks c pv' ++ (B ++ liveB c.a g), b ∈ σ.live ∧ (b ∈ σ1.live → b ∈ psBlocks c pv ++ R) := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · refine ⟨hpsl b hb, fun hl ↦ ?_⟩
      rw [hps'] at hb
      rcases List.mem_append.mp hb with hb | hb
      · refine old b hl fun q hq ↦ ?_
        rcases hpb q ⟨b, hb, hq⟩ with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)
      · exact List.mem_append_left _ (by rw [psBlocks_eq]; exact List.mem_append_right _ hb)
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨-, hn, hl⟩ := hB.2 b hb
        exact ⟨hl, fun hl1 ↦ old b hl1 (newR b hn)⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        obtain ⟨n, ⟨-, rfl⟩, hl, hn⟩ := hL j hj
        exact ⟨hl, fun hl1 ↦ old _ hl1 (newR (_, _) hn)⟩
  have hpos : ∀ b ∈ σ.live, 0 < b.2 := fun b hb ↦ (hla.2.2 b hb).2.2.2.2.1
  have hnd : (psBlocks c pv' ++ (B ++ liveB c.a g)).Nodup := by
    have n1 : (psBlocks c pv').Nodup := nodup_of_apart (List.pairwise_cons.mp hps.2.2.2.2.2.2.2).2 fun b hb ↦ hpos b (hpsl b hb)
    have n2 : B.Nodup := nodup_of_apart hB.1 fun b hb ↦ (hB.2 b hb).1
    have n3 : (liveB c.a g).Nodup := List.Nodup.map_on (fun i hi j hj he ↦ hinj i hi j hj (by
      have := congrArg Prod.fst he
      rwa [hst i (liveGhosts_still i hi), hst j (liveGhosts_still j hj)] at this)) (by decide)
    have self : ∀ b ∈ σ.live, InRange b.1 b.2 b.1 := fun b hb ↦ by
      have := inRange_lt' (a := b.1) (hpos b hb)
      rwa [BitVec.add_zero] at this
    have inB : ∀ b ∈ B, InBlk B b.1 := fun b hb ↦ by
      have := inBlk_of hb (hB.2 b hb).2.1.2.1 (hB.2 b hb).1
      rwa [BitVec.add_zero] at this
    refine List.nodup_append.mpr ⟨n1, List.nodup_append.mpr ⟨n2, n3, fun b hb b' hb' he ↦ ?_⟩, fun b hb b' hb' he ↦ ?_⟩
    · subst he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb'
      exact hWf j hj (inB _ hb)
    · subst he
      have hx := (hpr b.1 ⟨b, List.mem_cons_of_mem _ hb, self b (hpsl b hb)⟩).2.2.2
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact hx (.inl (inB b hb'))
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb'
        exact hx (.inr (.inr ⟨j, hj, rfl⟩))
  have hsp : rspOf st.data = rspOf m1 := by
    have e := hA.m.regs .rsp (.ptr 0 8) hr
    have b1 : (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
      show ((C.regions g)[0]?.map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]
      show g 17 = _
      rw [show rspOf c.m0 = rspOf (here c.m0 m1) from rfl, ← hA.fixed.base]
      bv_omega
    rw [h1.call.rsp]
    refine Eq.trans e ?_
    show (C.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b1]
    show rspOf c.m0 - BitVec.ofNat 64 2464 + 8#64 = rspOf c.m0 - BitVec.ofNat 64 2456
    bv_omega
  -- the frame's bytes that changed are below the pushed registers
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - 2464 := H.sub hS
  have stk : ∀ q, scratchRet c.m0 c.S q → st.data.dmem.get? q ≠ m1.dmem.get? q → Mine c.S (balancePs c.m0) (psBlocks c pv ++ R) c.m0 q := fun q hq hne ↦ by
    have hq' := H.stkR.mp hq
    by_cases hp : (rspOf c.m0).toNat - 48 ≤ q.toNat
    · refine absurd ?_ hne
      obtain ⟨t, ht⟩ : ∃ t, q.toNat = (rspOf c.m0).toNat - 48 + t := ⟨q.toNat - ((rspOf c.m0).toNat - 48), by omega⟩
      have e : q = rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (2416 + t) := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hfr]; omega)
      rw [e]
      exact h1.pushes_same hE hs1 hS hA hrs hw (by omega)
    · exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  have hg5 : g 5 = reg c.m0 .rdi := hA.fixed.regs .rdi
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf c.m0 = rspOf (here c.m0 m1) from rfl, ← hA.fixed.base]
    bv_omega
  refine ⟨pv', h1.back hE hS' (W := Mine c.S (balancePs c.m0) (psBlocks c pv ++ R) c.m0) hsp hdf ⟨hrt.1, hrt.2.1.1, hrt.2.1.2.1⟩ hrt.2.1.2.2 (fun q hq ↦ srcU q (hrt.2.2 q hq)) (fun q h2 h3 hm ↦ hk.mem.getRt (fun hx ↦ (src q hx).elim h2 h3) hm)
    (fun b hb hb' ↦ hk.live b (List.mem_filter.mpr ⟨hb, decide_eq_true fun hx ↦ hb' (List.mem_append_right _ hx)⟩) fun hx ↦ hb' (hpb1 b hx)) hk.fresh.1 (fun q hne ↦ ?_) (fun _ h ↦ h)
    (fun b hb hb0 q hq ↦ srcU q (hk.fresh.2 b hb (fun hx ↦ hb0 (List.mem_of_mem_filter hx)) q hq)) hown hnd, hgr, hps⟩
  refine Classical.byContradiction fun hno ↦ hne (hA.frame q fun hx ↦ hno ?_)
  rcases hx with ⟨r, hr, b, n, hb, h2, h3⟩ | hx | hx | hx
  · rw [hd] at hr
    have hb : (C.regions g)[r.1]? = some (b, n) := hb
    simp only [dirtyF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [Cut.regions_get, hrs] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only at h2 h3
      rw [h17, hfr] at h2 h3
      have h3 : q.toNat < (rspOf c.m0).toNat - 2464 + 2464 := h3
      exact .inr (.inr (stk q (H.stkR.mpr (by omega)) hne))
    · rw [Cut.regions_get, hrs1] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only at h2 h3
      rw [hg5] at h2 h3
      refine absurd (hk.result q ((inRange_iff ?_).mpr ⟨by omega, h3⟩)) hne
      obtain ⟨-, -, -, -, -, hreg⟩ := pre_frame (h1.enter hE hs1 (Counts.all h1)).toBalanceEntry
      exact (hreg.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
  · exact (srcU q (hx.imp_left fun hx ↦ .inl hx)).imp_right (·.imp Option.isNone_iff_eq_none.mp fun hx ↦ .inr (.inr hx))
  · by_cases c1 : (σ01).own q
    · exact (srcU q (.inl (.inl c1))).imp_right (·.imp Option.isNone_iff_eq_none.mp fun hx ↦ .inr (.inr hx))
    by_cases c2 : InRegions ((a1).ps.regions (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.stackArg (here c.m0 m1) 8))) q
    · rw [h1.stackArg hE (by omega) le_rfl] at c2
      obtain ⟨r, hr, hq⟩ := c2
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr ⟨r, List.mem_append_left _ hr, hq⟩)))
    by_cases c3 : scratchRet c.m0 c.S q
    · exact .inr (.inr (stk q c3 hne))
    by_cases c4 : (m1.dmem.get? q).isSome
    · exact absurd hx (not_out_of c1 c2 c3 c4)
    · exact .inr (.inl (Option.not_isSome_iff_eq_none.mp c4))
  · exact .inr (.inl (Option.isNone_iff_eq_none.mp hx))

end

#guard_axioms Body.loopBack

end

end ProverAsm.Bus.X64.Balance.CutState
