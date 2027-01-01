module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Store
public import ProverX64V3Clmul.Execute.GrowLoop
public import ProverX64V3Clmul.Execute.GrowCall
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Segment::spread` (x86-64): the stack's push and the next cell

- `link_step` (`222`): a cell that was linked is pushed on the stack, `grow_one` first when the stack
  is full; any other goes on to the next cell (`136`);
- `next_step` (`136`): the next linked cell (`140`), or, none left, the free (`241`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt toNat_sub_of_le not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn call_in)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (word_of_write)
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)
open ProverX64V3Clmul.Execute.WalkMem.Spread (VecHdr.block_of_ne apart_sub trunc32_toNat word_kept
  add_one_toNat eval_shl2 block4_pos block4_pairwise mem_foldl_erase_block)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (CellState)
open ProverAsm.Model.Hints (GPow)

public section

section
variable [Kraken.Labels] {c : SCtx} {x : St} {th mh : VecHdr} {todo ps : List Nat} {i p : Nat}
  {m m' : MachineData}

/-- The stack's header, 16 bytes of the frame. -/
theorem hdr_frame (P : c.Pre) {q : BitVec 64} (hq : InRange (c.F + 40#64) 16 q) :
    InRange c.F 160 q :=
  inRange_of_off (o := 40) (k := 16) (by have := P.frameNw; unfold NoWrap at this ⊢; omega)
    (by decide) hq

/-- **`grow_one`'s precondition on the stack.** -/
theorem stackPre (P : c.Pre) (I : SInv c x (th.block 4 ++ mh.block 4) m) (hr : rspOf m = c.F)
    (hs : StackAt c th todo m.dmem) (hdi : reg m .rdi = c.F + 40#64) :
    GrowOnePreFor 4 c.rt c.S x.σ th m := by
  have hsub := (P.sub (.inl hr)).1
  have hF := P.F_toNat
  have hT := P.T_le
  have htop := P.R_top
  unfold SCtx.T at hT
  have hon := (I.callPre P hr).toSegOn
  have h40 : (c.F + 40#64).toNat = c.F.toNat + 40 := toNat_add_of_lt (i := 40) (by omega)
  have hsr : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.F.toNat - c.S := by
    rw [hr]; exact toNat_sub_of_le (by omega)
  have hof := fun q (hq : InRange (c.F + 40#64) 16 q) ↦
    I.off P (.inl (scratchRet_of_scratch' (P.frame_scratch (hdr_frame P hq))))
  have bnw : ∀ b ∈ th.block 4, NoWrap b.1 b.2 := fun b hb ↦
    (I.offTmp P (List.mem_append_left _ hb)).2.1
  have bst : ∀ b ∈ th.block 4, ∀ q, InRange b.1 b.2 q → ¬ scratchRet c.m0 c.T q := fun b hb q hq ↦
    I.tmp_stack P ⟨b, List.mem_append_left _ hb, hq⟩
  have hn1 : NoWrap (c.F + 40#64) 16 := by unfold NoWrap; omega
  have hn2 : NoWrap (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8) := by unfold NoWrap; omega
  unfold GrowOnePreFor
  rw [hdi]
  refine ⟨(by call_rule I.df), hon.rt, ⟨hs.cap, ?_⟩, hs.lt, fun b hb ↦ ?_, Grow.disjoint_cons2 hn1 hn2 bnw ?_
    (fun b hb ↦ ?_) (fun b hb ↦ ?_) block4_pairwise, fun q ⟨r, hr', hq⟩ ↦ ?_, fun l hl i hi hq ↦ ?_⟩
  · rw [show c.F + 40#64 + 8#64 = c.F + BitVec.ofNat 64 48 by rw [BitVec.add_assoc]; rfl]
    exact hs.ptr
  · have hl := I.live (List.mem_append_right _ (List.mem_append_left _ hb))
    exact ⟨hl, (I.la.2.2 b hl).1, bnw b hb⟩
  · show Apart (c.F + 40#64) 16 (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8)
    unfold Apart; omega
  · exact apart_of_bytes (x := (c.F + 40#64, 16)) (b := b) hn1 (bnw b hb) (Nat.succ_pos _)
      (block4_pos hb) fun q h1 h2 ↦ bst b hb q h2
        (scratchRet_of_scratch' (P.frame_scratch (hdr_frame P h1)))
  · exact apart_of_bytes (x := (rspOf m - BitVec.ofNat 64 c.S, c.S + 8)) (b := b) hn2 (bnw b hb)
      (Nat.succ_pos _) (block4_pos hb) fun q h1 h2 ↦ bst b hb q h2 (hsub q h1)
  · rw [List.mem_singleton.1 hr'] at hq
    exact (hof q hq).2.1
  · exact P.call.rt.2.2.2.2.2 l hl i hi (scratchRet_of_scratch' (P.frame_scratch (hdr_frame P hq)))

/-- **What `grow_one` on the stack takes.** -/
theorem stackIn (P : c.Pre) (I : SInv c x (th.block 4 ++ mh.block 4) m) (hr : rspOf m = c.F) (hdi : reg m .rdi = c.F + 40#64)
    (hfit : AnyStop c.E ∨ ProverX64V3Clmul.Runtime.GrowFits 4 th) : GrowIn c.E x.σ c.S 4 th m := by
  have hfr : ∀ {q}, InRange (reg m .rdi) 16 q → scratchRet c.m0 c.T q := fun hq ↦
    scratchRet_of_scratch' (P.frame_scratch (hdr_frame P (by rwa [hdi] at hq)))
  refine ⟨(I.segIn P hr).stk, fun d q hq ↦ P.stkE (hfr hq) d, thaw_of P.acc.seg.frozen I.held.table fun q hq hw ↦ ?_, hfit⟩
  have hf : Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb q := hq.elim (fun ht ↦ .inr (.inl ht))
    fun ⟨b, hb, hq⟩ ↦ .inl ⟨b, mem_segRegions_iff.2 (.inl (.inr (I.g ▸ hb))), hq⟩
  obtain ⟨h1, h2, h3⟩ := (I.onTop P).foot hf
  rcases hw with hw | hw | (hw | ⟨b, hb, hw⟩) | hw
  · exact h1 hw
  · exact h2 (scratchRet_of_scratch' ((P.sub (.inl hr)).2 q hw))
  · exact h2 (hfr hw)
  · exact (I.off P (.inr ⟨b, List.mem_append_left _ hb, hw⟩)).2.2 hf
  · exact not_isNone_of_isSome h3 hw

/-- **The stack grown**: in the pass's state after `grow_one`, the pointer at `16` still the old. -/
theorem SInv.grown (P : c.Pre) (I : SInv c x (th.block 4 ++ mh.block 4) m) (hr : rspOf m = c.F)
    (hs : StackAt c th todo m.dmem) (hdi : reg m .rdi = c.F + 40#64) (hfull : todo.length = th.cap.toNat)
    (hp : GrowOnePostFor 4 4 c.rt c.S x.σ th m m') :
    ∃ σ' th', SInv c { x with σ := σ' } (th'.block 4 ++ mh.block 4) m' ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      StackAt c th' todo m'.dmem ∧ todo.length < th'.cap.toNat ∧
      (∀ j < frameBytes, (j < 40 ∨ 56 ≤ j) →
        m'.dmem.get? (c.F + BitVec.ofNat 64 j) = m.dmem.get? (c.F + BitVec.ofNat 64 j)) ∧
      ∀ q, InRegions (mh.block 4) q → m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨σ', y, hrt, hraw, hcapE, hsz, -, -, hcopy, hl, hmv, hno, -, hhole, hdf⟩ := hp
  rw [hdi] at hrt hraw hno
  have hcap : y.cap.toNat = max (2 * th.cap.toNat) 4 := hcapE
  obtain ⟨I2, hag⟩ := I.rt P (.inl hr) (os := th.block 4) (ns := y.block 4) (rest := mh.block 4)
    (slot := InRange (c.F + 40#64) 16) (List.Perm.refl _) hrt
    (fun q hq ↦ ⟨P.frame_scratch (hdr_frame P hq), hno q ⟨_, List.mem_singleton_self _, hq⟩⟩)
    (fun b ↦ by
      rw [hl, List.mem_append, mem_foldl_erase_block (by decide)
        I.la.2.1])
    (fun b hb ↦ ⟨block4_pos hb, hmv.imp (fun e ↦ by rwa [e] at hb) fun h ↦ h b hb⟩)
    block4_pairwise hhole hdf
  refine ⟨σ', y, I2, hrt.1.1, ⟨hraw.1, ?_, by omega, hsz, fun i hi ↦ ?_, hs.cells⟩, by omega,
    fun j hj hjs ↦ ?_, fun q hq ↦ hag q (.inr hq)⟩
  · have := hraw.2
    rwa [show c.F + 40#64 + 8#64 = c.F + BitVec.ofNat 64 48 by rw [BitVec.add_assoc]; rfl] at this
  · have hi' : i < todo.length := by simpa using hi
    exact Grow.wordAt_of_copy hcopy (hs.vec i hi) (by omega)
  · refine hag _ (.inl ⟨(P.frame_above hr hj).1, (P.frame_above hr hj).2, fun h ↦ ?_⟩)
    have hj1 : InRange (c.F + BitVec.ofNat 64 j) 1 (c.F + BitVec.ofNat 64 j) := by
      unfold InRange; simp
    have hj2 : j < 168 := hj
    exact not_both_off (o := j) (k := 1) (o' := 40) (k' := 16) P.frameNw (by omega) (by decide)
      (by omega) hj1 h

end

variable [Host] {c : SCtx} {k : Nat} {s : SegMem GPow} {todo rest : List Nat} {p : Nat}

/-- **The push** (`232`), its room there. -/
theorem push_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {x : St} {th mh : VecHdr} {ps : List Nat} {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 232)) (E : In c x th mh todo ps i p st.data)
    (hroom : todo.length < th.cap.toNat) :
    Eventually c.E.tr (AtNext c k x.s (p :: todo) (ps.drop (i + 1))) st := by
  have hc0 : th.cap ≠ 0 := fun h ↦ by rw [h] at hroom; simp at hroom
  have hblk : th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := VecHdr.block_of_ne hc0
  have hbm : (th.ptr, 4 * th.cap.toNat) ∈ th.block 4 := by rw [hblk]; exact List.mem_singleton_self _
  have hbt := List.mem_append_left (mh.block 4) hbm
  have hOb := E.inv.offTmp P hbt
  have hlt := E.stack.lt
  have hle : 4 * todo.length + 4 ≤ 4 * th.cap.toNat := by omega
  set e := th.ptr + BitVec.ofNat 64 (4 * todo.length) with he
  have hOe : Off c.F c.sa st.data.dmem e 4 := hOb.sub hle (by decide)
  have hve : Apart c.vp 24 e 4 :=
    apart_sub (E.inv.v_blk P (List.mem_append_right _ hbt)) hOb.2.1 hle (by decide)
  let env := senv c.F c.sa c.vp st.data [(e, 4)] []
  have hwf : env.WFRo := E.inv.wf1 P hOe fun _ ↦ hve
  have hin : OIn c.E env := P.env_in (.own fun j hj ↦ E.inv.tmpE P ⟨_, hbt, inRange_of_off hOb.2.1 hle (Hints.inRange_off0 hj)⟩)
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hb3 : env.base 3 = e := senv_base (r := 0) rfl
  have hr3 : env.regions[3]? = some (e, 4) := rfl
  have hlen : (Sym.load 0 8 8).eval env = BitVec.ofNat 64 todo.length := fw_load senv_base0 E.lp.1
  have hm : Match env pushS st.data := match_body ⟨rfl, trivial⟩ E.rsp E.r14 trivial ⟨by
      show pushA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [pushA, eval_mkAdd64, eval_mkBin, ofInt0, hb3, fw_load (o := 16) senv_base0 E.lp.2,
        ofNat_toNat, hlen, he]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega, trivial⟩ trivial
  refine walk_exp hE hp push_walk hwf hin (by simp [pushE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hsub : ∀ q, InRange e 4 q → InRange th.ptr (4 * th.cap.toNat) q := fun q hq ↦
    inRange_of_off hOb.2.1 hle hq
  have I1 := E.inv.leafT P hwf h0 rfl hr3 (fun q hq ↦ ⟨_, hbt, hsub q hq⟩) O (by simp) E.inv.df
  -- The blocks but the pushed element.
  have hs := (leaf_mem hwf O).2
  have hsame : ∀ q, InRegions (th.block 4 ++ mh.block 4) q → ¬ InRange e 4 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq hne ↦ hs q fun ⟨w, hw, h⟩ ↦ by
    have inF : ∀ {o}, o + 8 ≤ frameBytes → InRange (env.base 0 + BitVec.ofNat 64 o) 8 q → False :=
      fun ho h ↦ E.inv.tmp_stack P hq (P.frame_stack (by
        rw [senv_base0] at h; exact inRange_of_off P.frameNw ho h))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only at h
    · exact inF (by decide) h
    · exact inF (by decide) h
    · rw [hb3, add0] at h; exact hne h
  have hlenP : lenP1.eval env = BitVec.ofNat 64 (todo.length + 1) := by
    show BinOp.apply .add .W64 ((Sym.load 0 8 8).eval env) (BitVec.ofNat 64 1) = _
    rw [hlen]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hl8 : fw c st1.data.dmem 8 (p :: todo).length := by
    have := fw_put (o := 8) O h0 (by decide) (v := lenP1) rfl
    rwa [hlenP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have hnew : WordAt st1.data.dmem e 4 p := by
    have := word_of_write O.hm hr3 (o := 0) (n := 4) (by decide) (v := t32 .rbp)
      (fun j hj ↦ by rw [O.mem]; interval_cases j <;> rfl) (x := p) (by
        show (UnOp.apply .trunc .W32 (reg st.data .rbp)).toNat = p
        rw [trunc32_toNat, E.rbp, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := E.p32; omega : p < 2 ^ 64), Nat.mod_eq_of_lt E.p32])
      (by have := E.p32; omega)
    rwa [add0] at this
  have hvec : VecW st1.data.dmem th.ptr (p :: todo).reverse := by
    intro j hj
    have hj' : j < todo.length + 1 := by simpa using hj
    by_cases hjl : j < todo.length
    · have hg : (p :: todo).reverse[j] = todo.reverse[j]'(by simpa using hjl) := by
        simp only [List.reverse_cons]
        exact List.getElem_append_left (by simpa using hjl)
      rw [hg]
      refine WordAt.of_agree (E.stack.vec j (by simpa using hjl)) fun t ht ↦ ?_
      have hq : InRange (th.ptr + BitVec.ofNat 64 (4 * j)) 4
          (th.ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t) := Hints.inRange_off0 ht
      exact hsame _ ⟨_, hbt, inRange_of_off hOb.2.1 (by show 4 * j + 4 ≤ 4 * th.cap.toNat; omega) hq⟩
        (not_both_off (o' := 4 * todo.length) (k' := 4) hOb.2.1
          (by show 4 * j + 4 ≤ 4 * th.cap.toNat; omega) hle (.inl (by omega)) hq)
    · obtain rfl : j = todo.length := by omega
      have hg : (p :: todo).reverse[todo.length] = p := by simp
      rw [hg]
      exact hnew
  have hmem : ∀ q, InRegions (mh.block 4) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q ⟨b, hb, hq⟩ ↦ hsame q ⟨b, List.mem_append_right _ hb, hq⟩ fun h ↦ by
      have hab : Ap (th.ptr, 4 * th.cap.toNat) b :=
        (List.pairwise_append.1 (List.pairwise_append.1 E.inv.nodup).2.1).2.2 _ hbm b hb
      exact not_inRange_of_apart' hOb.2.1 (E.inv.offTmp P (List.mem_append_right _ hb)).2.1 hab
        (hsub q h) hq
  refine .done _ ⟨hpc1, x, th, mh, ps, i, rfl, rfl, E.lt, I1, by rw [O.rsp, senv_base0]; rfl,
    by rw [O.r14 rfl]; exact senv_base1, E.fix.keep O h0 rfl,
    ⟨fw_keep O h0 (by decide) rfl E.stack.cap, fw_keep O h0 (by decide) rfl E.stack.ptr,
      by simpa using hroom, hlt, hvec, fun q hq ↦ ?_⟩,
    ⟨hl8, fw_keep O h0 (by decide) rfl E.lp.2⟩, fw_keep O h0 (by decide) rfl E.mptr,
    fw_keep O h0 (by decide) rfl E.mcap, E.mle, E.mlt, E.mvec.keep E.mle hmem,
    fun h ↦ (O.ks .r12 (by simp [passK])).trans (E.r12 h),
    fun h ↦ (O.ks .r15 (by simp [passK])).trans (E.r15 h), E.ile⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact E.p32
  · exact E.stack.cells q hq

/-- **After a store** (`222`): a cell that was linked pushed. -/
theorem link_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hG : GrowOneE c.E u32GrowOneLabel 4 4 c.rt c.S)
    (hfit : ∀ {hd : VecHdr}, todo.length = hd.cap.toNat → AnyStop c.E ∨ ProverX64V3Clmul.Runtime.GrowFits 4 hd)
    {z : CellState} {st : MachineState} (h : AtLink c k s todo rest p z st) :
    Eventually c.E.tr (fun st' ↦
      AtNext c k s (if decide (z = .linked) then p :: todo else todo) rest st' ∨ c.E.Stp st') st := by
  obtain ⟨hpc, x, th, mh, ps, i, rfl, rfl, E, hr13⟩ := h
  let env := senv c.F c.sa c.vp st.data [] [] (Host.addrOf (k + 230)).toBitVec
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  have hz : zNl.eval env = !decide (z = .linked) := by
    show (!CmpOp.apply .eq .W8 (reg st.data .r13) (BitVec.ofNat 64 1)) = _
    rw [hr13]
    cases z <;> decide
  have hle := E.stack.le
  have hcap := th.cap.isLt
  have hroom := eval_neS (fw_load (env := env) senv_base0 E.lp.1)
    (fw_load (env := env) senv_base0 E.stack.cap) (by omega) hcap
  have hks : ∀ r ∈ [Reg64.rbp, .r12, .r15], r ∈ pushK := fun r hr ↦ hr
  refine walk_exp hE hp link_walk hwf hin ⟨trivial, trivial, rfl, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      trivial⟩
  · -- Not linked.
    have O := OkAt.of hm1 hS
    have hc := hc.1
    dsimp only at hc
    rw [hz] at hc
    have hzl : decide (z = .linked) = false := by simpa using hc
    have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
    refine .done _ (.inl ⟨hpc1, x, th, mh, ps, i, rfl, rfl, E.lt, ?_⟩)
    rw [hzl]
    exact ⟨E.inv.of_same P hd O.hm.df, by rw [O.rsp, senv_base0]; rfl,
      by rw [O.r14 rfl]; exact senv_base1, hd ▸ E.fix, hd ▸ E.stack, hd ▸ E.lp, hd ▸ E.mptr,
      hd ▸ E.mcap, E.mle, E.mlt, hd ▸ E.mvec, fun h ↦ (O.ks .r12 (by simp [passK])).trans (E.r12 h),
      fun h ↦ (O.ks .r15 (by simp [passK])).trans (E.r15 h), E.ile⟩
  · -- Linked, the stack with room.
    have O := OkAt.of hm1 hS
    obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [zRoom, hroom] at c1
    rw [hz] at c2
    have hzl : decide (z = .linked) = true := by simpa using c2
    have hne : todo.length ≠ th.cap.toNat := by simpa using c1
    rw [hzl]
    exact (push_step P hE hp hpc1 (E.same P (leaf_same hwf O) O.hm.df
      (by rw [O.rsp, senv_base0]; rfl) (by rw [O.r14 rfl]; exact senv_base1) fun r hr ↦
        O.ks r (hks r hr)) (by omega)).monoR fun _ h ↦ .inl h
  -- Linked, the stack full: `grow_one`.
  have O := OkAt.of hm1 hS
  obtain ⟨c1, c2, -⟩ := hc
  dsimp only at c1 c2
  rw [zRoom, hroom] at c1
  rw [hz] at c2
  have hzl : decide (z = .linked) = true := by simpa using c2
  have hfull : todo.length = th.cap.toNat := by simpa using c1
  rw [hzl]
  have I1 := E.inv.leafF P hwf h0 rfl O rfl E.inv.df
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, senv_base0]; exact ofInt0 _
  have hrdi1 : reg st1.data .rdi = c.F + 40#64 := by
    rw [O.rv (.rdi, .ptr 0 40) (by simp)]
    show env.base 0 + BitVec.ofInt 64 40 = _
    rw [senv_base0]; rfl
  have k1 : ∀ o n, 8 ≤ o → o + 8 ≤ frameBytes → fw c st.data.dmem o n → fw c st1.data.dmem o n :=
    fun o n h8 ho h ↦ fw_keep O h0 ho (by simp [clear, retW]; omega) h
  have hs1 : StackAt c th todo st1.data.dmem := E.stack.keep
    (fun o n ho h ↦ k1 o n (by omega) (by unfold frameBytes; omega) h) fun q ⟨b, hb, hq⟩ ↦
      E.inv.leafF_blk P hwf h0 rfl O rfl ⟨b, List.mem_append_left _ hb, hq⟩
  refine call_in (env := env) hpc1 (hG x.σ th) ⟨stackPre P I1 hrsp1 hs1 hrdi1, stackIn P I1 hrsp1 hrdi1 (hfit hfull)⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  obtain ⟨σ', th', I2, hsv, hs2, hlt2, hfr, hmh⟩ := I1.grown P hrsp1 hs1 hrdi1 hfull hpost
  have k2 : ∀ o n, 8 ≤ o → o + 8 ≤ frameBytes → (o + 8 ≤ 40 ∨ 56 ≤ o) → fw c st.data.dmem o n →
      fw c st2.data.dmem o n := fun o n h8 ho hs h ↦
    fw_agree (fun j h1 h2 ↦ hfr j (by omega) (by omega)) (k1 o n h8 ho h)
  have hks2 : ∀ r ∈ pushK, reg st2.data r = reg st.data r := fun r hr ↦ (hsv r (by
    simp only [pushK, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl)).trans (O.ks r hr)
  -- The new pointer, to `8(%rsp)`.
  let env2 := senv c.F c.sa c.vp st2.data [] []
  have hwf2 : env2.WFRo := I2.wf0 P
  have hin2 : OIn c.E env2 := P.env_in .nil
  have h02 : env2.regions[0]? = some (c.F, frameBytes) := rfl
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have h142 : reg st2.data .r14 = c.sa := (hsv .r14 rfl).trans ((O.r14 rfl).trans senv_base1)
  have hm2 : Match env2 plainS st2.data := match_body trivial hrsp2' h142 trivial trivial trivial
  refine walk_exp hE hp grew_walk hwf2 hin2 (by simp [grewE, AllOf, Stop.RetOk]) hpc2 hm2
    ⟨fun S2 hS2 st3 hm3 _ hpc3 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm3 hS2
  have I3 := I2.leafF P hwf2 h02 rfl O2 rfl I2.df
  have k3 : ∀ o n, o + 8 ≤ frameBytes → clear [⟨0, 16, 8, .load 0 48 8⟩] o = true →
      fw c st2.data.dmem o n → fw c st3.data.dmem o n := fun o n h1 h2 h ↦ fw_keep O2 h02 h1 h2 h
  have hblk3 : ∀ q, InRegions (th'.block 4 ++ mh.block 4) q →
      st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hq ↦
    I2.leafF_blk P hwf2 h02 rfl O2 rfl hq
  have h16 : fw c st3.data.dmem 16 th'.ptr.toNat := by
    have := fw_put (o := 16) O2 h02 (by decide) (v := .load 0 48 8) rfl
    rwa [fw_load (o := 48) senv_base0 hs2.ptr, ofNat_toNat] at this
  have E3 : In c { x with σ := σ' } th' mh todo ps i p st3.data := by
    refine ⟨⟨I3, by rw [O2.rsp, senv_base0]; rfl, by rw [O2.r14 rfl]; exact senv_base1,
      Fix.keep O2 h02 rfl fun q hq ↦ k2 _ _ (by have := fix_off hq; omega)
        (by have := fix_off hq; unfold frameBytes; omega) (by have := fix_off hq; omega) (E.fix q hq),
      hs2.keep (fun o n ho h ↦ ?_) fun q ⟨b, hb, hq⟩ ↦ hblk3 q ⟨b, List.mem_append_left _ hb, hq⟩,
      ⟨k3 8 _ (by decide) rfl (k2 8 _ le_rfl (by decide) (by decide) E.lp.1), h16⟩,
      k3 32 _ (by decide) rfl (k2 32 _ (by decide) (by decide) (by decide) E.mptr),
      k3 80 _ (by decide) rfl (k2 80 _ (by decide) (by decide) (by decide) E.mcap), E.mle, E.mlt,
      E.mvec.keep E.mle fun q hq ↦ ?_,
      fun h ↦ (O2.ks .r12 (by simp [pushK])).trans ((hks2 .r12 (by simp [pushK])).trans (E.r12 h)),
      fun h ↦ (O2.ks .r15 (by simp [pushK])).trans ((hks2 .r15 (by simp [pushK])).trans (E.r15 h)),
      E.ile⟩, E.lt, (O2.ks .rbp (by simp [pushK])).trans ((hks2 .rbp (by simp [pushK])).trans E.rbp),
      E.p32⟩
    · rcases ho with rfl | rfl
      · exact k3 40 n (by decide) rfl h
      · exact k3 48 n (by decide) rfl h
    · obtain ⟨b, hb, hqb⟩ := hq
      exact (hblk3 q ⟨b, List.mem_append_right _ hb, hqb⟩).trans ((hmh q ⟨b, hb, hqb⟩).trans
        (E.inv.leafF_blk P hwf h0 rfl O rfl ⟨b, List.mem_append_right _ hb, hqb⟩))
  exact (push_step P hE hp hpc3 E3 hlt2).monoR fun _ h ↦ .inl h

/-- **The next cell** (`136`): at `140`, or, none left, the free. -/
theorem next_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {st : MachineState}
    (h : AtNext c k s todo rest st) :
    Eventually c.E.tr (AtElem c k s todo rest) st := by
  obtain ⟨hpc, x, th, mh, ps, i, rfl, rfl, hi, E⟩ := h
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  have hmle := E.mle
  have hmlt := E.mlt
  have hn : nextO.eval env = BitVec.ofNat 64 (4 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r15) = _
    rw [E.r15 hi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, show 4 + 4 * i = 4 * (i + 1) by ring]
  have hz : (SBool.cmp .eq .W64 (.reg .r12) nextO).eval env = decide (ps.length = i + 1) := by
    show CmpOp.apply .eq .W64 (reg st.data .r12) (nextO.eval env) = _
    rw [hn, E.r12 hi, LoopEnv.eq_eval (by omega) (by omega), Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]; omega
  have fin : ∀ {S : SState} {st1 : MachineState} {ks : List Reg64} {rv : List (Reg64 × Sym)},
      OkAt env true 8 ks [] rv [] S st1.data →
      (i + 1 < ps.length → Reg64.r12 ∈ ks ∧ (Reg64.r15, nextO) ∈ rv) →
      Elem c x th mh todo ps (i + 1) st1.data := fun O h ↦ by
    have hd := leaf_same hwf O
    exact ⟨E.inv.of_same P hd O.hm.df, by rw [O.rsp, senv_base0]; rfl,
      by rw [O.r14 rfl]; exact senv_base1, hd ▸ E.fix, hd ▸ E.stack, hd ▸ E.lp, hd ▸ E.mptr,
      hd ▸ E.mcap, hmle, hmlt, hd ▸ E.mvec, fun h' ↦ (O.ks _ (h h').1).trans (E.r12 hi),
      fun h' ↦ (O.rv _ (h h').2).trans hn, hi⟩
  refine walk_exp hE hp next_walk hwf hin (by simp [nextE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · have hc := hc.1
    dsimp only at hc
    rw [hz, decide_eq_true_eq] at hc
    refine .done _ ⟨?_, x, th, mh, ps, i + 1, rfl, rfl, fin (OkAt.of hm1 hS) fun h ↦ by omega⟩
    rw [ite_eq_left (List.drop_eq_nil_of_le (by omega))]; exact hpc1
  · have hc := hc.1
    dsimp only at hc
    rw [hz, decide_eq_false_iff_not] at hc
    refine .done _ ⟨?_, x, th, mh, ps, i + 1, rfl, rfl, fin (OkAt.of hm1 hS) fun _ ↦ by simp⟩
    rw [ite_eq_right fun h ↦ by have := List.drop_eq_nil_iff.1 h; omega]; exact hpc1

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
