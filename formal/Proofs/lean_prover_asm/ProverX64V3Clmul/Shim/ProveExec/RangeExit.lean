module

import ProverX64V3Clmul.Runtime.DfRun
public import ProverX64V3Clmul.Shim.ProveExec.Range
public import ProverX64V3Clmul.Shim.ProveExec.Layout
public import ProverX64V3Clmul.Shim.ProveExec.Seg
public import ProverX64V3Clmul.Shim.ProveExec.Link
public import ProverX64V3Clmul.DropGlue.Layout.Spec
public import ProverAsm.Layout.X64.Frag.Spec
public import ProverAsm.Contract.Bus.LayoutHeight
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Err(WitnessOutOfRange)`: from `112` to the return of `cpu::prove_execution`

`drop_step`: the call of `drop_glue::<Layout>` at `112` frees the blocks of the layout, which are the only new blocks
since `69` (`LayoutLeft`). `range_exit`: from the `Err` exit of the `layout_of` fragment (`LayoutOfFragErr`) to the
return: the runtime's memory, the live blocks and the freed blocks are as `ErrPost` says for every error exit, and the
result has the error's tag and the stack's log-size.

The drop calls itself once for each level of the layout's coordinates, which is at most `2` (`layoutHeight_layoutOf`):
with `free`'s stack `Sf`, the drop needs `Sf + 256` bytes below the frame.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open ProverAsm.Layout.X64.Frag (FrontPlaced)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverX64V3Clmul.Shim.Drop
open ProverAsm.Statement.Commit.X64 (Fresh Regions frameAt InRegions)
open ProverAsm.Contract.Bus.Callees (LayoutAt LayoutLeft)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks layoutHeight layoutHeight_layoutOf)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len code1)
open ProverX64V3Clmul.DropGlue.Layout (cF cCode lCode layoutDrop_spec)
open ProverAsm.Model.End (fieldOf)

public section

/-! ## The live blocks after a drop -/

/-- A block that a list has no more often than the freed blocks is not left. -/
theorem not_mem_eraseAll {b : Blk} : ∀ (bs l : List Blk), l.count b ≤ bs.count b → b ∉ eraseAll bs l
  | [], l, h => List.count_eq_zero.mp (Nat.le_zero.mp h)
  | c :: bs, l, h => not_mem_eraseAll bs (l.erase c) (by
      rw [List.count_erase]
      rw [List.count_cons] at h
      omega)

theorem mem_of_eraseAll {b : Blk} : ∀ (bs l : List Blk), b ∈ eraseAll bs l → b ∈ l
  | [], _, h => h
  | _ :: bs, _, h => List.mem_of_mem_erase (mem_of_eraseAll bs _ h)

/-- A live block is listed once. -/
theorem live_count {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b : Blk} (hb : b ∈ σ.live) :
    σ.live.count b ≤ 1 := by
  by_contra hc
  have hs : (List.replicate 2 b).Sublist σ.live := List.replicate_sublist_iff.mpr (by omega)
  have hp := List.Pairwise.sublist hs h.2.1
  have ha : Apart b.1 b.2 b.1 b.2 := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
  have hpos := (h.2.2 b hb).2.2.2.2.1
  unfold Apart at ha
  omega

/-- **After the layout's blocks are freed, only the old blocks are live.** -/
theorem live_after {σ σ1 : RtState} {m d : MachineData} {a : BitVec 64} {bs : List Blk}
    {L : ProverAsm.Model.Layout.LayoutRs} (hL : LayoutLeft σ σ1 m d a bs L) (hla : LiveApart σ1 d.dmem) {b : Blk}
    (hb : b ∈ eraseAll bs σ1.live) : b ∈ σ.live := by
  have h1 := mem_of_eraseAll bs _ hb
  refine (hL.live b h1).resolve_right fun h ↦ not_mem_eraseAll bs σ1.live ?_ hb
  exact (live_count hla h1).trans (List.one_le_count_iff.mpr h)

/-! ## The frame at `69` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {a : RunMem} {B : BitVec 64 → Nat} {m d : MachineData}

omit [Host] in
/-- A byte of the frame that the head built, as a number from its RSP. -/
theorem frame_num (hnw : (rspOf d).toNat + 2936 ≤ 2 ^ 64) {o n : Nat} (hon : o + n ≤ 2888) {q : BitVec 64} :
    InRange (frameAt d o) n q ↔ (rspOf d).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + o + n :=
  inRange_num (ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)) (by omega)

/-- The numbers of the frame: RSP at `69`, from the entry's. -/
theorem HeadPre.nums (h : HeadPre rt S σ a B m) (hA : At69 m d) :
    (rspOf d).toNat + 2936 = (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ S + 2944 ≤ (rspOf m).toNat := by
  have h1 := rsp_num h.run hA.rsp
  have hT := h.run.T
  have htop := h.run.top
  have hP : hF.P = 2936 := rfl
  rw [hP] at h1 hT
  omega

/-- A byte of the call's stack is data memory at `69`, and not the runtime's. -/
theorem HeadPre.stack69 (h : HeadPre rt S σ a B m) (hA : At69 m d) {q : BitVec 64}
    (hq : scratchRet m (S + hF.P + 8) q) : ¬ σ.own q ∧ (d.dmem.get? q).isSome = true :=
  ⟨(h.stack hq).1, hA.kept _ (h.stack hq).2⟩

/-- The stack below the frame at `69`, its first eight bytes included, is the call's. -/
theorem HeadPre.low69 (h : HeadPre rt S σ a B m) (hA : At69 m d) {q : BitVec 64}
    (hq : (rspOf d).toNat - (S + 8) ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 2936) :
    scratch m (S + hF.P + 8) q := by
  obtain ⟨h1, h2, h3⟩ := h.nums hA
  have hP : hF.P = 2936 := rfl
  rw [scratch_iff h.run.T, hP]
  omega

omit [Host] in
/-- The regions of the frame that the fragment may write, as numbers. -/
theorem regions_num (hnw : (rspOf d).toNat + 2936 ≤ 2 ^ 64) {q : BitVec 64}
    (hq : InRegions (proveLayoutOfLoc.frame d) q) :
    ((rspOf d).toNat ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 144) ∨
      ((rspOf d).toNat + 152 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 192) ∨
      ((rspOf d).toNat + 200 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 2888) := by
  obtain ⟨r', hr, hq⟩ := hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have hs : s ∈ [(0, 144), (152, 40), (200, 2688)] := hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have := (frame_num hnw (o := 0) (n := 144) (by decide)).mp hq
    omega
  · have := (frame_num hnw (o := 152) (n := 40) (by decide)).mp hq
    omega
  · have := (frame_num hnw (o := 200) (n := 2688) (by decide)).mp hq
    omega

/-- The piece from the entry to `69` as a `Frame`. -/
theorem At69.frame (h : HeadPre rt S σ a B m) (hA : At69 m d) :
    Frame rt σ σ (InRange (rspOf m - BitVec.ofNat 64 hF.P) hF.P) (fun _ ↦ False) m d :=
  Frame.of_writes h.run.pre hA.kept hA.same fun _ hp ↦ scratch_ret (frame_in h.run hp)

/-- The fragment's piece as a `Frame`. -/
theorem fragRt_frame {W : BitVec 64 → Prop} {d' : MachineData} (hf : FragRt rt (S + 8) σ σ1 W d d')
    (hng : NoGift σ σ1 d) (hth : SameThreads σ σ1) :
    Frame rt σ σ1 (fun q ↦ scratch d (S + 8) q ∨ W q) (fun _ ↦ False) d d' := by
  obtain ⟨-, ⟨hinv, hla, hgot⟩, -, hk, -, hs⟩ := hf
  refine ⟨fun p hp ↦ hk p fun h ↦ hp (.inl h), hinv, hla, hs.mono fun p hp ↦ ?_,
    fun p hp ↦ (hng p hp).imp_right .inl, hgot, hth⟩
  rcases hp with hp | hp | hp | hp
  · exact .inl hp
  · exact .inr (.inl (.inl hp))
  · exact .inr (.inr (.inr hp))
  · exact .inr (.inl (.inr hp))

/-! ## The call at `112` -/

/-- **The call of the layout's drop**, from `112` to `113`: the blocks `bs` of the layout are given back. -/
theorem drop_step {k k3 k4 Sf : Nat} (hp : Placed (pe.take 118) k) (hp3 : Placed lCode k3) (hp4 : Placed cCode k4)
    (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m) (hA : At69 m d)
    (hP : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d) {W : BitVec 64 → Prop} {bs : List Blk}
    {L : ProverAsm.Model.Layout.LayoutRs} {st : MachineState} (hW : Frame rt σ σ1 W (fun _ ↦ False) d st.data)
    (hr : rspOf st.data = rspOf d) (hdi : reg st.data .rdi = frameAt d 2432)
    (hfr : ∀ b ∈ bs, Fresh (S + 8) σ σ1 d st.data b.1 b.2)
    (hL : LayoutLeft σ σ1 d st.data (proveLayoutOfLoc.layout d) bs L) (hh : layoutHeight L ≤ 2)
    (hpc : st.pc = Host.addrOf (k + 112)) {R : MachineState → Prop}
    (cont : ∀ st3 σ2, Frame rt σ1 σ2 (scratch st.data (S + 8)) (InBlocks bs) st.data st3.data →
      σ2.live = eraseAll bs σ1.live → HoleKept st.data st3.data → st3.data.df = false → rspOf st3.data = rspOf st.data →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) → st3.pc = Host.addrOf (k + 113) →
      Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  have hlen := pe_len
  obtain ⟨n1, n2, n3⟩ := h.nums hA
  have hr' : (rspOf st.data).toNat = (rspOf d).toNat := by rw [hr]
  have hpre : RtPre rt (S + 8) σ1 st.data := RtPre.of_frame hP.2.2.2.1 hW hr le_rfl fun _ hx ↦ hx.elim
  have hk : Left σ (a.given B m.dmem (reg m .rdx)) [] m st.data.dmem :=
    ⟨List.nil_prefix, fun q hq hs ↦ hW.1 q (fun hx ↦ hq (.inl (hx.resolve_right id))) (hA.kept q hs)⟩
  -- the bytes of the frame's stack
  have hlow : ∀ q : BitVec 64, (rspOf d).toNat - (S + 8) ≤ q.toNat → q.toNat < (rspOf d).toNat + 2936 →
      ¬ σ.own q ∧ (d.dmem.get? q).isSome = true := fun q h1 h2 ↦ h.stack69 hA (scratch_ret (h.low69 hA ⟨h1, h2⟩))
  -- the block's bytes
  have hbs : ∀ q, InBlocks bs q → σ.own q ∨ (d.dmem.get? q).isNone = true := fun q ⟨b, hb, hq⟩ ↦ by
    obtain ⟨e, hi⟩ := inRange_eq_add hq
    rw [e]
    exact ((hfr b hb).1.2.2 _ hi).1.imp_right fun hx ↦ hx.resolve_right id
  have hbsl : ∀ q, InBlocks bs q → ¬ ((rspOf d).toNat - (S + 8) ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 2936) :=
    fun q hq ⟨h1, h2⟩ ↦ (hbs q hq).elim (hlow q h1 h2).1 fun hx ↦ not_isNone_of_isSome (hlow q h1 h2).2 hx
  let env := FE hF m st.data [] (Host.addrOf (k + 112 + (sl pe 112 1).length)).toBitVec
  have hwf : env.WF := wf0 ⟨h.run.frm_mapped (st := st) hk, h.run.frm_noWrap⟩
  have hm : Match env nS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(hr.trans hA.rsp).trans frm8.symm, trivial⟩ trivial trivial trivial
  obtain ⟨S', x, hx, rfl, ⟨hmem, hrsp, hkeep⟩, hrdi⟩ := xLayoutDrop
  refine hm.df_then (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.call dropLayoutLabel) (Host.addrOf (k + 112 + (sl pe 112 1).length)) st')
    (head_in hp (by omega) (by decide)) hx hwf (fun _ _ ↦ rfl) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf rfl hkeep
  have hst : (rspOf st.data - 8#64).toNat = (rspOf d).toNat - 8 := by
    rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega), hr']
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    show stackBelow m (hF.P + 8) + BitVec.ofInt 64 0 = _
    rw [frm0, hr, hA.rsp]
  have hr2 : (rspOf st2.data).toNat = (rspOf d).toNat - 8 := by rw [hrsp2, hst]
  have hF' : (stackBelow m (hF.P + 8)).toNat = (rspOf d).toNat - 8 := by
    rw [h.run.base]
    have hP : hF.P = 2936 := rfl
    omega
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    cases hb'
    simp only at h1 h2
    rw [inRange_num hst (by omega)]
    rw [hF'] at h1 h2
    omega
  have hpre2 : RtPre rt S σ1 st2.data := RtPre.of_push (j := 8) hpre hrsp2 hsv.2 hso
  have hw8 : ∀ q, InRange (rspOf st.data - 8#64) 8 q → scratch st.data (S + 8) q := fun q hq ↦ by
    rw [inRange_num hst (by omega)] at hq
    rw [scratch_iff (by omega)]
    omega
  have hf1 : Frame rt σ1 σ1 (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre hsv.2 hso fun q hq ↦ scratch_ret (hw8 q hq)
  have hh2 : HoleKept st.data st2.data := HoleKept.of_sameOutside hso fun q hq ↦
    stackOk_mapped hpre.1 (scratch_ret (hw8 q hq))
  -- the layout's bytes
  have hdi2 : reg st2.data .rdi = proveLayoutOfLoc.layout d := by
    refine (hm2.regs .rdi _ hrdi).trans ?_
    exact hdi
  have hlo : ∀ {q : BitVec 64}, InRange (proveLayoutOfLoc.layout d) 208 q →
      (rspOf d).toNat + 2432 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 2432 + 208 := fun hq ↦
    (frame_num (by omega) (o := 2432) (n := 208) (by decide)).mp hq
  obtain ⟨⟨hnw, -⟩, -, hga⟩ := hP.2.2.2.2.2.2.1.1 (proveLayoutOfLoc.layout d, 208) (by simp)
  have hsame2 : ∀ q, InRange (proveLayoutOfLoc.layout d) 208 q ∨ InBlocks bs q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    rw [inRange_num hst (by omega)] at hx
    rcases hq with hq | hq
    · have := hlo hq
      omega
    · exact hbsl q hq (by omega)
  obtain ⟨hLA, hLb⟩ := hL.layout st2.data.dmem hsame2
  have eS : S - 64 + cF.P + 8 = S := by
    have hP : cF.P = 56 := rfl
    omega
  have hsc2 : ∀ q, scratchRet st2.data S q → (rspOf d).toNat - (S + 8) ≤ q.toNat ∧ q.toNat < (rspOf d).toNat := by
    intro q hq
    rw [scratchRet_iff (by omega) (by omega)] at hq
    omega
  have VC : Pre cF rt (S - 64) σ1 [(proveLayoutOfLoc.layout d, 88)] bs st2.data := {
    ok := ⟨by decide, by decide⟩
    pre := by rw [eS]; exact hpre2
    df := .of (by have := hP.2.1; omega) (hdf2.trans hL.df)
    obj := fun o ho ↦ by
      obtain rfl := List.mem_singleton.mp ho
      have hin : ∀ i < 88, InRange (proveLayoutOfLoc.layout d) 208 (proveLayoutOfLoc.layout d + BitVec.ofNat 64 i) :=
        fun i hi ↦ NativeRustcX64.inRange_lt (by omega)
      have hl : ∀ i < 88, ¬ σ.own (proveLayoutOfLoc.layout d + BitVec.ofNat 64 i) ∧
          (d.dmem.get? (proveLayoutOfLoc.layout d + BitVec.ofNat 64 i)).isSome = true := fun i hi ↦ by
        have := hlo (hin i hi)
        exact hlow _ (by omega) (by omega)
      refine ⟨fun i hi ↦ hsv.2 _ (hW.kept_at (hl i hi).2 (hl i hi).1 id), ?_, fun i hi ↦ ⟨fun ho ↦ ?_, fun hs ↦ ?_⟩,
        fun l hl i hi hx ↦ hga l hl i hi (Nat.lt_of_lt_of_le (m := 88) hx (show 88 ≤ 208 by decide))⟩
      · unfold NoWrap at hnw ⊢
        simp only at hnw ⊢
        omega
      · rcases hW.2.2.2.2.1 _ ho with ho | ho | ho
        · exact (hl i hi).1 ho
        · exact not_isNone_of_isSome (hl i hi).2 ho
        · exact ho
      · rw [eS] at hs
        have h1 := hsc2 _ hs
        have h2 := hlo (hin i hi)
        dsimp only at h1
        omega
    objsApart := List.pairwise_singleton _ _
    live := fun b hb ↦ (hfr b hb).2.1
    nodup := hL.nodup
    blocks := fun b hb i hi ↦ by
      have hx : InBlocks bs (b.1 + BitVec.ofNat 64 i) := ⟨b, hb, NativeRustcX64.inRange_lt hi⟩
      refine ⟨fun hs ↦ ?_, fun o ho hq ↦ ?_⟩
      · rw [eS] at hs
        have := hsc2 _ hs
        exact hbsl _ hx (by omega)
      · obtain rfl := List.mem_singleton.mp ho
        have := hlo (Nat.lt_of_lt_of_le (m := 88) hq (show 88 ≤ 208 by decide))
        exact hbsl _ hx (by omega) }
  have hcall := (layoutDrop_spec (n := 2) (S := S - 64) hp3 hp4 hfree (by omega) L σ1 hh).apply hpc2.1
    (by rw [hdi2, ← hLb]; exact ⟨VC, hLA⟩)
  refine hcall.bind fun st3 ⟨hpc3, hrsp3, hpost, hh3⟩ ↦ ?_
  rw [hdi2, ← hLb] at hpost
  obtain ⟨σ2, hpost, hlv, hdf3⟩ := hpost
  rw [eS] at hpost
  refine cont st3 σ2 ((hf1.trans (Frame.of_postRel hpost fun _ hx ↦ hx)).mono (fun q hq ↦ ?_)
    fun q hq ↦ hq.resolve_left id) hlv (hh2.trans hh3) hdf3 ?_ (fun r hr ↦ (hpost.1.1 r hr).trans (hsv.1 r hr)) ?_
  · rcases hq with hq | hq
    · exact hw8 q hq
    · have := hsc2 q (scratch_ret hq)
      rw [scratch_iff (by omega)]
      omega
  · rw [hrsp3, hrsp2]
    exact BitVec.sub_add_cancel _ _
  · rw [hpc3, hpc2.2, sl_len (by omega)]

/-! ## From the fragment's `Err` exit to the return -/

/-- **The return with `Err(WitnessOutOfRange)`**: from the `Err` exit of the `layout_of` fragment at `112`, what every
error exit leaves (`ErrPost`), the error's tag and the stack's log-size in the result's first two words. -/
theorem range_exit {k k2 k3 k4 Sf : Nat} (hp : FrontPlaced k) (hp2 : Placed code1.code k2) (hp3 : Placed lCode k3)
    (hp4 : Placed cCode k4) (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m)
    (hA : At69 m d) (hP : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d) (hu : a.urLen = 0) {st : MachineState}
    (hE : LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data)
    (hpc : st.pc = Host.addrOf (k + 112)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', ErrPost rt (S + hF.P + 8) σ σ' (a.all B m.dmem (reg m .rdx)) m st'.data ∧
        fieldOf st'.data.dmem (reg m .rdi) 0 = witnessOutOfRangeTag ∧
        fieldOf st'.data.dmem (reg m .rdi) 1 = (proveLayoutOfLoc.layoutRs d).shape.mu) st := by
  obtain ⟨σ1, bs, hf, hng, hth, hregs, -, -, hfr, hL, -, ht, hmu⟩ := hE
  have hr : rspOf st.data = rspOf d := hf.1
  have hW := fragRt_frame hf hng hth
  obtain ⟨n1, n2, n3⟩ := h.nums hA
  have hr' : (rspOf st.data).toNat = (rspOf d).toNat := by rw [hr]
  refine drop_step hp.take hp3 hp4 hS hfree h hA hP hW hr
      (hregs (.rdi, fun m ↦ frameAt m 2432) (by simp [proveLayoutOfLoc])) hfr hL
    (layoutHeight_layoutOf _ _ _) hpc
    fun st3 σ2 hD hlv hh3 hdf3 hr3 hsv3 hpc3 ↦ ?_
  have hbs : ∀ q, InBlocks bs q → σ.own q ∨ (d.dmem.get? q).isNone = true := fun q ⟨b, hb, hq⟩ ↦ by
    obtain ⟨e, hi⟩ := inRange_eq_add hq
    rw [e]
    exact ((hfr b hb).1.2.2 _ hi).1.imp_right fun hx ↦ hx.resolve_right id
  -- a mapped byte that is not the runtime's, above the frame's low stack, is as before the drop
  have hkeep : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome = true → ¬ scratch st.data (S + 8) q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun q ho hq hs ↦
    hD.get_eq (fun h1 ↦ (hng q h1).elim ho (not_isNone_of_isSome hq)) hs
      (fun hb ↦ (hbs q hb).elim ho (not_isNone_of_isSome hq)) (hW.kept_at hq ho id)
  have hlow : ∀ q, scratch st.data (S + 8) q → (rspOf d).toNat - (S + 8) ≤ q.toNat ∧ q.toNat < (rspOf d).toNat :=
    fun q hq ↦ by
      rw [scratch_iff (by omega)] at hq
      omega
  -- the result's bytes
  have hresd : proveLayoutOfLoc.result d = reg m .rdi := hA.r14
  have hres : ∀ q, InRange (reg m .rdi) 32 q → ¬ σ.own q ∧ ¬ scratchRet m (S + hF.P + 8) q ∧
      (d.dmem.get? q).isSome = true := fun q hq ↦ by
    obtain ⟨g1, g2, g3⟩ := h.run.obj_off (o := (reg m .rdi, 296)) (by simp)
      (Nat.lt_of_lt_of_le (m := 32) hq (show 32 ≤ 296 by decide))
    exact ⟨g1, g2, hA.kept q g3⟩
  have hresk : ∀ q, InRange (reg m .rdi) 32 q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨g1, g2, g3⟩ := hres q hq
    exact hkeep q g1 g3 fun hs ↦ g2 (scratch_ret (h.low69 hA (by have := hlow q hs; omega)))
  -- the slots of the frame that the fragment leaves alone
  have hslot : ∀ q : BitVec 64, ((rspOf d).toNat + 144 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 152) ∨
      ((rspOf d).toNat + 192 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 200) ∨
      ((rspOf d).toNat + 2888 ≤ q.toNat ∧ q.toNat < (rspOf d).toNat + 2936) →
      st3.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
    have hsc := scratch_ret (h.low69 hA (q := q) (by omega))
    obtain ⟨g1, g2⟩ := h.stack69 hA hsc
    refine (hkeep q g1 g2 fun hs ↦ ?_).trans (hW.get_eq g1 (fun hw ↦ ?_) id g2)
    · have := hlow q hs
      omega
    · rcases hw with hs | hs | hs
      · rw [scratch_iff (by omega)] at hs
        omega
      · have := regions_num (by omega) hs
        omega
      · rw [hresd] at hs
        exact (hres q (Nat.lt_of_lt_of_le (m := 16) hs (by decide))).2.1 hsc
  have hF' : (stackBelow m (hF.P + 8)).toNat = (rspOf d).toNat - 8 := by
    rw [h.run.base]
    have hP : hF.P = 2936 := rfl
    omega
  have hat : ∀ {t : Nat}, t < 2944 →
      (stackBelow m (hF.P + 8) + BitVec.ofNat 64 t).toNat = (rspOf d).toNat - 8 + t := fun {t} ht ↦ by
    rw [KeccakGkr.toNat_add_of_lt (by omega), hF']
  have hfs : ∀ {o j : Nat}, (o = 144 ∨ o = 192) → j < 8 →
      stackBelow m (hF.P + 8) + BitVec.ofNat 64 (8 + o + j) = off (rspOf d) o + BitVec.ofNat 64 j ∧
        st3.data.dmem.get? (stackBelow m (hF.P + 8) + BitVec.ofNat 64 (8 + o + j)) =
          d.dmem.get? (off (rspOf d) o + BitVec.ofNat 64 j) := fun {o j} ho hj ↦ by
    have e : stackBelow m (hF.P + 8) + BitVec.ofNat 64 (8 + o + j) = off (rspOf d) o + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [hat (by omega), off, add_add_ofNat, KeccakGkr.toNat_add_of_lt (by omega)]
      omega
    refine ⟨e, ?_⟩
    rw [hslot _ (by rw [hat (by omega)]; omega), e]
  have hmapd : ∀ {o j : Nat}, (o = 144 ∨ o = 192) → j < 8 →
      (d.dmem.get? (off (rspOf d) o + BitVec.ofNat 64 j)).isSome = true := fun {o j} ho hj ↦
    (h.stack69 hA (scratch_ret (h.low69 hA (by
      rw [off, add_add_ofNat, KeccakGkr.toNat_add_of_lt (by omega)]
      omega)))).2
  -- the state at `113`
  have hAt : AtRange k a m st3 := {
    rsp := (hr3.trans hr).trans hA.rsp
    df := hdf3
    words := fun x hx ↦ by
      have hx' : 2896 ≤ x.2 ∧ x.2 + 8 ≤ 2944 := by revert x; decide
      refine BytesAt.of_same (hA.words x hx) fun i hi ↦ ?_
      have hi : i < 8 := by simpa using hi
      rw [add_add_ofNat]
      exact hslot _ (by rw [hat (by omega)]; omega)
    slotE := fun j hj ↦ (hfs (o := 192) (.inr rfl) hj).2.trans
      (Trace.bytes_of_wordAt ⟨fun i hi ↦ hmapd (.inr rfl) hi, hA.exec⟩ j hj)
    slotU := fun j hj ↦ (hfs (o := 144) (.inl rfl) hj).2.trans
      (Trace.bytes_of_wordAt ⟨fun i hi ↦ hmapd (.inl rfl) hi, hA.reads⟩ j hj)
    rbx := (hsv3 .rbx rfl).trans ((hregs (.rbx, fun m ↦ reg m .rcx) (by simp [proveLayoutOfLoc])).trans
        (hA.args .rcx (by simp)))
    r15 := (hsv3 .r15 rfl).trans (((hregs (.r15, fun m ↦ reg m .r15) (by simp [proveLayoutOfLoc])).trans hA.r15).trans
        (show (0 : BitVec 64) = BitVec.ofNat 64 a.urLen by rw [hu]; rfl))
    pc := hpc3 }
  -- the whole run so far
  have hall := (((hA.frame h).trans hW).trans hD).mono
    (W' := fun p ↦ scratch m (S + hF.P + 8) p ∨ InRange (reg m .rdi) 32 p) (G' := InBlocks bs) (fun p hp ↦ by
      rcases hp with (hp | hp | hp | hp) | hp
      · exact .inl (frame_in h.run hp)
      · rw [scratch_iff (by omega)] at hp
        exact .inl (h.low69 hA (by omega))
      · have := regions_num (by omega) hp
        exact .inl (h.low69 hA (by omega))
      · rw [hresd] at hp
        exact .inr (Nat.lt_of_lt_of_le (m := 16) hp (by decide))
      · have := hlow p hp
        exact .inl (h.low69 hA (by omega))) fun p hp ↦ hp.resolve_left fun h ↦ h.elim id id
  have hall' := hall.shrink (G' := fun _ ↦ False) fun p hp ↦ .inr
      ((hbs p hp).imp_right fun hx ↦ isNone_of_kept hA.kept hx)
  have hbo : ∀ b ∈ bs, b ∉ σ.live := fun b hb ↦ (hfr b hb).2.2
  refine (range_ret hp.take hp2 (by omega) hfree h hAt hall' (fun _ hp ↦ hp)
    (fun b hb ↦ by rw [hlv]; exact mem_eraseAll (hf.2.2.1 b hb) fun hx ↦ hbo b hx hb)
    (fun b hb ↦ live_after hL hW.2.2.1 (by rwa [hlv] at hb))
    (((hA.seg h (Z := fun _ ↦ True) fun _ _ ↦ trivial).hole.trans hL.hole).trans hh3)).mono
    fun st' ⟨g1, g2, σ', g3, g4⟩ ↦ ⟨g1, g2, σ', g3, ?_, ?_⟩
  · have hw := (ProverAsm.Bus.X64.wordAt_of_usizeAt ht).2
    rw [hresd] at hw
    have e : fieldOf st'.data.dmem (reg m .rdi) 0 = wordOf st'.data.dmem (reg m .rdi) 8 := by
      unfold fieldOf
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    refine e.trans ((wordOf_eq_of fun i hi ↦ ?_).trans hw)
    have hin : InRange (reg m .rdi) 32 (reg m .rdi + BitVec.ofNat 64 i) := NativeRustcX64.inRange_lt (by omega)
    exact (g4 _ hin).trans (hresk _ hin)
  · have hw := (ProverAsm.Bus.X64.wordAt_of_usizeAt hmu).2
    rw [hresd] at hw
    refine Eq.trans (wordOf_eq_of fun i hi ↦ ?_) hw
    show st'.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    have hin : InRange (reg m .rdi) 32 (reg m .rdi + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [add_add_ofNat]
      exact NativeRustcX64.inRange_lt (by omega)
    exact (g4 _ hin).trans (hresk _ hin)

end

/-! ## The function up to `118`, on its own precondition -/

section
open ProverAsm.Contract.Prove ProverAsm.Model.Orch ProverAsm.Model.End ProverAsm.Statement
open LeanVM.Protocol LeanVM.Prover LeanVM.Parameters

variable [Host] {Trace Block : Type} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat}
  {σ : RtState} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
  {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {ρ : Nat} {m : MachineData}

/-- **From the `Err` exit of the `layout_of` fragment (112) to the return**, with the function's postcondition for
`Err(WitnessOutOfRange)`, the hole left alone. `hmodel`: the layout that the code computed from the run in memory has
the model's stack. -/
theorem range_return {k k2 k3 k4 Sf : Nat} (hp : FrontPlaced k) (hp2 : Placed code1.code k2) (hp3 : Placed lCode k3)
    (hp4 : Placed cCode k4) (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf)
    (C : Callees (EntryTypes Trace Block)) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hL : LayoutPre (S + hF.P + 8) σ m) (hu : e.unconstrainedReads = []) {d : MachineData} (hA : At69 m d)
    (hmodel : (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu =
      (proveLayoutOfLoc.layoutRs d).shape.mu) {st : MachineState}
    (hE : LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) (hpc : st.pc = Host.addrOf (k + 112)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      HoleKept m st'.data ∧ ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ m st'.data) st := by
  obtain ⟨a, B, hH, hlen, hin⟩ := headPre_of hX h
  have h0 : a.urLen = 0 := hlen.trans (by rw [hu]; rfl)
  have hlt := hE.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
  refine (range_exit hp hp2 hp3 hp4 hS hfree hH hA (hA.layoutPre hH hL) h0 hE hpc).mono
    fun st' ⟨g1, g2, σ', g3, g4, _⟩ ↦ ⟨g1, g2, g3.hole, g3.freed h hH hin (rbl := []) ?_ List.nodup_nil
      (fun _ hb ↦ by cases hb) fun hx ↦ absurd hu hx⟩
  rw [← hmodel] at hlt
  have hb : proveExecBytes C x.prog x.input program e ks ρ = .error (.witnessOutOfRange
      (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu) := by
    simp [proveExecBytes, proveExecution, hu, hlt]
  rw [hb]
  exact ⟨g4, rfl⟩

/-- **`cpu::prove_execution` from its entry to `118`**, for a run without unconstrained reads: directive 118 with the
layout (`LayoutOfFragOk`), or the return with `Err(WitnessOutOfRange)` as the function's postcondition says, the hole
left alone, or a stop.

`hlo` is `layout_of`'s contract with `Sl` bytes of stack. `hmodel`: the layout that the code computes from the run in
memory at 69 has the model's stack. -/
theorem prove_to_layout {k k2 k3 k4 Sf Sl : Nat} (hp : Placed pe k) (hp2 : Placed code1.code k2)
    (hp3 : Placed lCode k3) (hp4 : Placed cCode k4) (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf)
    (hSl : Sl ≤ S) (hlo : ProverAsm.Contract.Bus.Callees.LayoutOfSpec rt Sl) (C : Callees (EntryTypes Trace Block))
    (hX : HeadRepr XR) (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hL : LayoutPre (S + hF.P + 8) σ m) (hu : e.unconstrainedReads = [])
    (hmodel : ∀ d, At69 m d →
      (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu =
        (proveLayoutOfLoc.layoutRs d).shape.mu) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ d, At69 m d ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ HoleKept m st.data ∧
        ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ m st.data) ∨ AtStop st)
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨a, B, hH, hlen, hin⟩ := headPre_of hX h
  have h0 : a.urLen = 0 := hlen.trans (by rw [hu]; rfl)
  refine Eventually.bind (head_spec hp hp2 (by omega) hfree hH) fun st hst ↦ ?_
  rcases hst with ⟨-, hpc, hA⟩ | ⟨h1, -⟩
  swap
  · exact absurd h0 h1
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at hA
  have hP := hA.layoutPre hH hL
  refine Eventually.bind (ProverAsm.Layout.X64.Frag.layoutOfFrag_spec hp rt (S + 8) Sl (by omega) hlo σ d hP)
    fun st hs ↦ ?_
  rcases hs with ⟨hpc, hO⟩ | ⟨hpc, hE⟩ | hs
  · exact .done _ (.inl ⟨hpc, d, hA, hO⟩)
  · exact (range_return hp hp2 hp3 hp4 hS hfree C hX h hL hu hA (hmodel d hA) hE hpc).mono fun _ hs ↦ .inr (.inl hs)
  · exact .done _ (.inr (.inr hs))

end

end

#guard_axioms drop_step
#guard_axioms range_exit
#guard_axioms range_return
#guard_axioms prove_to_layout

end ProverX64V3Clmul.Shim.ProveExec
