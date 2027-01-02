module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Whole
public import ProverAsm.Whir.Rec.Kit.Plain
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Model.Merkle.Complete.Groups
import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique, in the recursive prover

`sort_leaves`: from directive 6963 with two or more numbers in a held block to directive 7102, where the block starts with the numbers in ascending order, each once. The frame stays but for its words 0,
40 and 96, and the other held blocks do.

The stretch is taken as a function that is entered at its first state, RSP moved (`entryM`). `heap_kept` takes what such a function did to the heap back to the recursive prover's call.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F110 Base pn)
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Merkle (CutTree dedupAdjacent)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- **The leaves that the queries open**, in ascending order, each once. -/
def sortedOnce (qs : List Nat) : List Nat := dedupAdjacent (qs.mergeSort fun a b ↦ decide (a ≤ b))

/-- The word 8 `i` of the frame of the state `m`. -/
def wrd (m : MachineData) (i : Nat) : UInt64 := .ofBitVec (BitVec.ofNat 64 (wordOf m.dmem (rspOf m + BitVec.ofNat 64 (8 * i)) 8))

/-- The state `m` as the entry of a function with a frame of 96 bytes: RSP is 88 bytes higher, and the registers have the number, R14 and the words that stay. -/
def entryM (m : MachineData) (n : Nat) : MachineData :=
  { m with regs := { rsp := .ofBitVec (rspOf m + 88#64), rcx := .ofBitVec (BitVec.ofNat 64 n), rdx := .ofBitVec (reg m .r14), r8 := wrd m 1, r9 := wrd m 2, r10 := wrd m 3, r11 := wrd m 4, r12 := wrd m 6, r13 := wrd m 7, r14 := wrd m 8, r15 := wrd m 9 } }

/-- The function that the stretch is taken as: it reads `malloc`'s GOT slot, and the block `b` is its own. -/
def fxO [Kraken.Labels] (rt : Runtime) (σ : RtState) (m1 : MachineData) (S : Nat) (b : BitVec 64 × Nat) : Fx := ⟨rt, σ, m1, S, 96, InRange (gotAddr "malloc") 8, fun _ ↦ False, [b]⟩

end

public section

theorem sortedOnce_groups (t : CutTree) (ht : t.cut = 0) (qs : List Nat) : t.groups qs = sortedOnce qs := by
  unfold CutTree.groups sortedOnce
  rw [ht]
  simp

section
variable [Host] {rt : Runtime} {S S1 : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m1 d : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc 7728 blocks ps m0 σ1 lines (b :: own) m1)
include H hk

/-- **The function finds what it needs.** -/
theorem fxO_ok (hS : 7824 ≤ S) : Ok (fxO rt σ1 m1 (S - 7728) b) := by
  have hrt := hk.rtPre H (Sr := S - 7728) (by decide) (by omega)
  have hru := hk.rule H (by decide) (by omega)
  have hmem : b ∈ b :: own := List.mem_cons_self
  have hst : ∀ q, scratchRet m1 (S - 7728) q → (m1.dmem.get? q).isSome ∧ ¬ InRegions [b] q := fun q hq ↦ by
    have h0 := stk_ret H (hk.callee_ret H (by decide) (by omega) hq)
    exact ⟨hk.stk_map H h0, fun ⟨r, hr, hin⟩ ↦ hk.own_stk H hmem (List.mem_singleton.mp hr ▸ hin) h0⟩
  have hg : "malloc" ∈ runtimeSyms := by decide
  refine ⟨hrt.1, show 96 ≤ S - 7728 by omega, hru.1, (by decide : 96 % 16 = 0), fun q hq ↦ ?_, fun _ h ↦ h.elim, fun q hq ↦ ?_⟩
  · have hq : scratchRet m1 (S - 7728) q := hq.resolve_right id
    obtain ⟨h1, h2⟩ := hst q hq
    refine ⟨fun hb ↦ ?_, fun l hl i hi e ↦ hrt.2.2.2.2.2 l hl i hi (e ▸ hq)⟩
    rcases hb with hb | hb | hb
    · exact hrt.2.2.2.1 q hq hb
    · exact not_none_of_some h1 hb
    · exact h2 hb
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    obtain ⟨h1, -, h3⟩ := hrt.2.2.2.2.1.1 _ hg
    refine ⟨fun hb ↦ ?_, fun hs ↦ hrt.2.2.2.2.2 _ hg i hi (hs.resolve_right id)⟩
    rcases hb with hb | hb | ⟨r, hr, hin⟩
    · exact h3 i hi hb
    · exact not_none_of_some (h1.1 i hi) hb
    · exact hrt.2.2.2.2.1.2.1 _ (hk.own.live _ hmem) _ hg i hi (List.mem_singleton.mp hr ▸ hin)

/-- **What the function did**, for the recursive prover's call: its block is held still, and the frame from 104 on and the other blocks are the same. -/
theorem heap_kept (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : 7824 ≤ S) (hp : Hp (fxO rt σ1 m1 (S - 7728) b) [b] d) (hsp : rspOf d = rspOf m0 - BitVec.ofNat 64 recFrame) :
    ∃ σ2, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines (b :: own) d ∧ FrSame m0 recFrame (recFrame + 8 + 8) [(0, 104)] m1.dmem d.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m1.dmem d.dmem := by
  have hfr : recFrame = 7816 := rfl
  have h1 := H.rsp
  have h2 := hAr.wrap
  have hmem : b ∈ b :: own := List.mem_cons_self
  have hnd := own_nodup hk.own hk.la
  have hbn : b ∉ own := (List.nodup_cons.mp hnd).1
  obtain ⟨⟨σ2, hh⟩, hdf⟩ := hp
  -- The state with RSP past the function's return slot.
  obtain ⟨m2, hm2⟩ : ∃ m2 : MachineData, m2 = { m1 with regs := { rsp := .ofBitVec (rspOf m1 + 8#64) } } := ⟨_, rfl⟩
  have e2 : m2.dmem = m1.dmem := by rw [hm2]
  have hrs2 : rspOf m2 = rspOf m0 - BitVec.ofNat 64 7720 := by
    have : rspOf m2 = rspOf m1 + 8#64 := by rw [hm2]; rfl
    rw [this, hk.rsp]
    bv_omega
  have hk2 : CallKept rt S σ T pool wp tb cell sc 7720 blocks ps m0 σ1 lines (b :: own) m2 := by
    have hret := hk.ret
    have hdf1 := hk.df
    refine ⟨hrs2, by rw [hm2]; exact hdf1, e2 ▸ hk.saved, ?_, ?_, e2 ▸ hk.inTask, e2 ▸ hk.mem, hk.old, hk.offLines, hk.own⟩
    · rw [hm2]; exact hret
    · obtain ⟨freed, hf, hD, hK⟩ := hk.run
      refine ⟨freed, hf, ?_, e2 ▸ hK⟩
      unfold DispatchRt at hD ⊢
      rw [e2]
      exact hD
  have hst : ∀ q, scratchRet m1 (S - 7728) q → scratch m2 (S - 7720) q := fun q hq ↦ by
    have n1 : (rspOf m1).toNat = (rspOf m0).toNat - 7728 := by rw [hk.rsp, H.sub (by omega)]
    have n2 : (rspOf m2).toNat = (rspOf m0).toNat - 7720 := by rw [hrs2, H.sub (by omega)]
    unfold scratchRet at hq
    unfold scratch
    have e1 : (rspOf m1 - BitVec.ofNat 64 (S - 7728)).toNat = (rspOf m0).toNat - S := by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
    have e3 : (rspOf m2 - BitVec.ofNat 64 (S - 7720)).toNat = (rspOf m0).toNat - S := by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
    rw [inRange_iff (by rw [e1]; omega), e1] at hq
    rw [inRange_iff (by rw [e3]; omega), e3]
    omega
  have hR : RtPostRel rt (S - 7720) σ1 σ2 (InRange b.1 b.2) (InRange b.1 b.2) m2 { d with regs := m2.regs } := by
    have hone : ∀ {q}, InRegions [b] q → InRange b.1 b.2 q := fun ⟨r, hr, hin⟩ ↦ List.mem_singleton.mp hr ▸ hin
    refine ⟨⟨fun _ _ ↦ rfl, fun q hq hs ↦ ?_⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ↦ ?_, fun q hq ↦ ?_, hh.rtAt.2.2, hh.thr⟩
    · exact hh.kept q (fun hx ↦ hq (hx.imp_right hone)) (by show (m1.dmem.get? q).isSome; rw [← e2]; exact hs)
    · rw [e2]
      refine hh.same q fun hx ↦ hq ?_
      rcases hx with (hx | hx | hx) | hx
      · exact .inl hx
      · exact .inr (.inr (.inr (e2 ▸ hx)))
      · exact .inr (.inr (.inl (hone hx)))
      · exact .inr (.inl (hst q (hx.resolve_right id)))
    · rw [e2]
      exact (hh.own q hq).imp_right fun hx ↦ hx.imp_right hone
  have hoff : ∀ b' ∈ own, ∀ q, InRange b'.1 b'.2 q → ¬ InRange b.1 b.2 q := fun b' hb q h3 h4 ↦ hbn (live_eq hk.la (hk.own.live _ hmem) (hk.own.live _ (List.mem_cons_of_mem _ hb)) h4 h3 ▸ hb)
  refine ⟨σ2, ?_, fun i hi hr ↦ ?_, ?_⟩
  · have hk3 := hk2.rtCall (old := [b]) (new := [b]) (own' := b :: own) (f' := 7720) H (by decide) (by omega) hR hrs2 hdf hh.live (fun b' hb' ↦ .inl (List.mem_singleton.mp hb' ▸ hmem)) (fun q hq ↦ .inr (.inr ⟨_, hmem, hq⟩))
      (fun q hq _ ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun b' hb' ↦ .inl (List.mem_singleton.mp hb' ▸ hmem))
      (fun b' hb' ↦ (List.mem_cons.mp hb').elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb' ↦ .inl ⟨List.mem_cons_of_mem _ hb', fun hx ↦ hbn (List.mem_singleton.mp hx ▸ hb')⟩) hnd
    exact ⟨hsp, hdf, hk3.saved, hk3.ret, hk3.run, hk3.inTask, hk3.mem, hk3.old, hk3.offLines, hk3.own⟩
  · have hi1 : 104 ≤ i := (hr (0, 104) List.mem_cons_self).resolve_left (Nat.not_lt_zero _)
    have hf := frSame_rt (F := 7712) (A := 8) (L := []) H hAr hk2 (by omega) hR fun o ho hw ↦ ?_
    · have := hf (i - 104) (by omega) fun _ h ↦ absurd h List.not_mem_nil
      have es : slot m0 7712 (i - 104) = slot m0 recFrame i := by
        apply BitVec.eq_of_toNat_eq
        rw [H.slot_nat hAr.wrap (F := 7712) (by omega) (by omega), H.slot_nat hAr.wrap (by omega) hi]
        omega
      rw [es, e2] at this
      exact this
    · have hst := (slot_cases H hAr (F := 7712) (by omega) ho).1
      exact ((hk.own_src hmem hw).elim hst.1 fun ⟨b', hb, h⟩ ↦ hst.2.2 ⟨b', List.mem_cons_of_mem _ hb, h⟩).elim
  · have := ownSame_cons (ps_same_rt H (F := 7712) hk2 (by decide) (by omega) hR fun q hq hw ↦ hk.own_ps H hmem hw hq) (ownSame_rt H hk2 (by decide) (by omega) hR (fun b' hb' ↦ List.mem_cons_of_mem _ hb') hoff)
    rwa [e2] at this

end

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {p : BitVec 64} {qs : List Nat} {k : Nat} {s0 st : MachineState} {Q : MachineState → Prop}

/-- **The queries' copy is sorted, and each number is kept once.** -/
theorem sort_leaves (hp : Placed code k) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt S0) (hS0 : S0 + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
    (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines ((p, 8 * qs.length) :: own) st.data) (hn : 2 ≤ qs.length)
    (hpc : st.pc = Host.addrOf (k + 6963)) (hbp : reg st.data .rbp = p) (hl : UsizesAt st.data.dmem p qs) (w80 : FrWord m0 80 qs.length st.data) (hr : Reaches s0 st)
    (cont : ∀ st' σ2, st'.pc = Host.addrOf (k + 7102) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines ((p, 8 * qs.length) :: own) st'.data → reg st'.data .rbp = p →
      (reg st'.data .rdi).toNat = (sortedOnce qs).length → UsizesAt st'.data.dmem p (sortedOnce qs) → (sortedOnce qs).length ≤ qs.length →
      FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8), (40, 48), (96, 104)] st.data.dmem st'.data.dmem → OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hfr : recFrame = 7816 := rfl
  have h1 := H.rsp
  have hmem : (p, 8 * qs.length) ∈ (p, 8 * qs.length) :: own := List.mem_cons_self
  have hlv := hk.la.2.2 _ (hk.own.live _ hmem)
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = entryM st.data qs.length := ⟨_, rfl⟩
  have e1 : m1.dmem = st.data.dmem := by rw [hm1]; rfl
  have r1 : rspOf m1 = rspOf m0 - BitVec.ofNat 64 7728 := by
    have : rspOf m1 = rspOf st.data + 88#64 := by rw [hm1]; rfl
    rw [this, hk.rsp, hfr]
    bv_omega
  have hk1 : CallKept rt S σ T pool wp tb cell sc 7728 blocks ps m0 σ1 lines ((p, 8 * qs.length) :: own) m1 := by
    have hret := hk.ret
    have hdf1 := hk.df
    refine ⟨r1, by rw [hm1]; exact hdf1, e1 ▸ hk.saved, ?_, ?_, e1 ▸ hk.inTask, e1 ▸ hk.mem, hk.old, hk.offLines, hk.own⟩
    · rw [hm1]; exact hret
    · obtain ⟨freed, hf, hD, hK⟩ := hk.run
      refine ⟨freed, hf, ?_, e1 ▸ hK⟩
      unfold DispatchRt at hD ⊢
      rw [e1]
      exact hD
  obtain ⟨x, hx⟩ : ∃ x, x = fxO rt σ1 m1 (S - 7728) (p, 8 * qs.length) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Cx, v = ⟨qs.length, 0, fun i ↦ qs.getD i 0, reg st.data .r14, 0, p⟩ := ⟨_, rfl⟩
  have hok : Ok x := hx ▸ fxO_ok H hk1 (by omega)
  have hrt := hk1.rtPre H (Sr := S - 7728) (by decide) (by omega)
  have hw : Here x v := by
    subst hx hv
    exact ⟨hok, rfl, by show 0 < qs.length; omega, (hrt.2.2.2.2.1.1 "malloc" (by decide)).2.1, by decide, fun i hi ↦ inRange_lt hi⟩
  have hnew : v.new = [(p, 8 * qs.length)] := by rw [hv]; rfl
  have hp0 : Hp x v.new st.data := by
    have h0 := Hp.start (x := x) (by rw [hx]; exact ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩) (fun b' hb' ↦ by rw [hx] at hb' ⊢; obtain rfl := List.mem_singleton.mp hb'; exact hk.own.live _ hmem) (by rw [hx]; exact hk1.df)
    obtain ⟨⟨σ', hh⟩, hdf⟩ := h0
    have egv : x.gv = v.new := by rw [hx, hnew]; rfl
    have ed : x.m0.dmem = st.data.dmem := by rw [hx]; exact e1
    rw [egv] at hh
    refine ⟨⟨σ', ?_⟩, hk.df⟩
    exact ⟨ed ▸ hh.rtAt, hh.thr, by rw [egv]; exact ed ▸ hh.kept, fun _ _ ↦ congrFun (congrArg _ ed.symm) _, by rw [egv]; exact hh.own, by rw [egv]; exact hh.live, by rw [egv]; exact hh.base, by rw [egv]; exact hh.fresh, fun _ h ↦ absurd h List.not_mem_nil⟩
  obtain ⟨g, hg⟩ : ∃ g, g = g0 x (fun j ↦ if j = 18 then gotAddr "malloc" else p) := ⟨_, rfl⟩
  have g2 : g 2 = BitVec.ofNat 64 qs.length := by rw [hg, hx, hm1]; rfl
  have g19 : g 19 = p := by rw [hg]; rfl
  have hf : Fixed x.m0 x.F g := hg ▸ g0_fixed x _
  have g17 : g 17 + BitVec.ofNat 64 8 = rspOf st.data := by
    have := hf.base
    rw [show x.F = 96 by rw [hx]; rfl, show rspOf x.m0 = rspOf st.data + 88#64 by rw [hx, hm1]; rfl] at this
    bv_omega
  have hF : F79 v g st.data := by
    refine ⟨⟨by rw [g2, hv], by rw [hg, hx, hm1, hv]; rfl, by rw [hg, hx, hm1, hv]; rfl, by rw [hg]; rfl, by rw [g19, hv]⟩, by rw [hv]; exact hn, fun j hj ↦ ?_⟩
    have hj : j < qs.length := by rw [hv] at hj; exact hj
    rw [hv]
    show wordOf st.data.dmem (p + BitVec.ofNat 64 (8 * j)) 8 = qs.getD j 0 >>> 0
    rw [List.getD_eq_getElem _ _ hj, Nat.shiftRight_zero]
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt (hl.2 j hj)).2
  have hb0 : (c6963.envAt k g st.data).base 0 = g 17 := rfl
  have slot8 : ∀ o : Nat, g 17 + BitVec.ofNat 64 (o + 8) = slot m0 recFrame o := fun o ↦ by
    rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc, g17, hk.rsp]
    rfl
  have h0 : HAt x k c6963 v.new (F79 v) g st := by
    obtain ⟨hR, ha⟩ := F79.good (k := k) hw g st.data hF hp0
    refine .start hok hf hp0 hR hpc rfl (fun q hq ↦ ?_) (fun w hw' i hi ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) ha (fun _ _ ↦ congrFun (congrArg _ (show st.data.dmem = x.m0.dmem by rw [hx]; exact e1.symm)) _) hF
    · have hq : q ∈ R := hq
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (show rspOf st.data = (c6963.envAt k g st.data).base 0 + BitVec.ofInt 64 8 by rw [hb0]; exact g17.symm)
      · exact hbp.trans g19.symm
      · exact (show g 3 = reg st.data .r14 by rw [hg, hx, hm1]; rfl).symm
    · have hmp : ∀ o < 104, (st.data.dmem.get? (slot m0 recFrame o)).isSome := fun o ho ↦ hk.stk_map H ((slot_cases H hAr (F := recFrame) (by omega) (by omega)).2.2 (by omega))
      have key : ∀ {j y : Nat}, j < 13 → g y = BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 (8 * j)) 8) → i < 8 →
          st.data.dmem.get? ((c6963.envAt k g st.data).base 0 + BitVec.ofNat 64 (8 * j + 8 + i)) = some (NativeRustcX64.Sym.byteOf ((Sym.var y).eval (c6963.envAt k g st.data)) i) := fun {j y} hj hy hi ↦ by
        have es : ∀ o : Nat, rspOf st.data + BitVec.ofNat 64 o = slot m0 recFrame o := fun o ↦ by rw [← slot8, ← g17, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
        rw [hb0, BitVec.ofNat_add, ← BitVec.add_assoc, slot8]
        refine known_word ?_ hi
        show ProverAsm.Runtime.WordAt st.data.dmem (slot m0 recFrame (8 * j)) 8 (g y).toNat
        rw [hy, es, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt _ _)]
        refine ⟨fun t ht ↦ ?_, rfl⟩
        have := hmp (8 * j + t) (by omega)
        rwa [← slot8, show 8 * j + t + 8 = 8 * j + 8 + t by omega, BitVec.ofNat_add, ← BitVec.add_assoc, slot8] at this
      have hw' : w ∈ L.words := by simpa [c6963, Lay.cut] using hw'
      have g80 : g 2 = BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 (8 * 10)) 8) := by
        have := w80.2
        rw [show fr m0 80 = rspOf st.data + BitVec.ofNat 64 (8 * 10) by rw [hk.rsp]; rfl] at this
        rw [g2, this]
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key (j := 10) (by decide) g80 hi
      · exact key (j := 1) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 2) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 3) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 4) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 6) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 7) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 8) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · exact key (j := 9) (by decide) (by rw [hg, hx, hm1]; rfl) hi
      · have e96 : g 17 + BitVec.ofNat 64 96 = rspOf x.m0 := by
          have := hf.base
          rwa [show x.F = 96 by rw [hx]; rfl] at this
        show st.data.dmem.get? (g 17 + BitVec.ofNat 64 (96 + i)) = some (NativeRustcX64.Sym.byteOf (g 16) i)
        rw [hf.ret, BitVec.ofNat_add, ← BitVec.add_assoc, e96, show x.m0.dmem = st.data.dmem by rw [hx]; exact e1]
        refine get?_of_word (fun t ht ↦ ?_) hi
        have := hmp (88 + t) (by omega)
        rwa [← slot8, show 88 + t + 8 = 96 + t by omega, BitVec.ofNat_add, ← BitVec.add_assoc, e96] at this
  have hvn : v.n = qs.length := by rw [hv]
  have hsz : 8 * qs.length < 2 ^ 63 := Nat.lt_trans hlv.2.2.2.1 (by decide)
  have hn60 : v.n < 2 ^ 60 := by rw [hvn]; omega
  have ert : x.rt = rt := by rw [hx]; rfl
  refine (eventually_reaches ((s6963 hp hw hn60 (S0 := S0) (by rw [ert]; exact hsort) (by rw [hx]; show S0 + 96 ≤ S - 7728; omega) h0).bind fun st1 ⟨F, h1⟩ ↦ r7069 hp hw hn60 _ 1 F st1 (Nat.le_refl _) h1)).bind fun st2 ⟨⟨w, F, G, g', h2⟩, hr2⟩ ↦ ?_
  have f := h2.p
  have hgr := Kept.groups ⟨0, 0, fun _ _ ↦ default⟩ f.srt f.kept hvn fun i hi ↦ by rw [hv]; show (qs.getD i 0) >>> 0 = qs[i] >>> 0; rw [List.getD_eq_getElem _ _ hi]
  rw [sortedOnce_groups _ rfl] at hgr
  have hwl : (sortedOnce qs).length = w := by rw [← hgr]; simp
  have hwn : w ≤ qs.length := hvn ▸ f.kept.le
  have hsp : rspOf st2.data = rspOf m0 - BitVec.ofNat 64 recFrame := by
    have := h2.rspB (o := 8) rfl
    rw [this, show x.F = 96 by rw [hx]; rfl, show rspOf x.m0 = rspOf m1 by rw [hx]; rfl, r1, hfr]
    bv_omega
  have hg17 : g' 17 = g 17 := by rw [base_eq h2.at2.fixed, base_eq hf]
  have hp2 : Hp (fxO rt σ1 m1 (S - 7728) (p, 8 * qs.length)) [(p, 8 * qs.length)] st2.data := by rw [← hx, ← hnew]; exact h2.hp
  obtain ⟨σ2, k1, k2, k3⟩ := heap_kept H hk1 hAr (by omega) hp2 hsp
  rw [e1] at k2 k3
  have gfix : ∀ y ∈ [2, 8, 9, 10, 11, 12, 13, 14, 15, 16], g' y = g y := fun y hy ↦ by
    have key : ∀ r : Reg64, g' r.idx = g r.idx := fun r ↦ (h2.at2.fixed.regs r).trans (hf.regs r).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [key .rcx, key .r8, key .r9, key .r10, key .r11, key .r12, key .r13, key .r14, key .r15, h2.at2.fixed.ret.trans hf.ret.symm]
  have same : ∀ w ∈ L.words, ∀ i < 8, st2.data.dmem.get? (g 17 + BitVec.ofNat 64 (w.off + i)) = st.data.dmem.get? (g 17 + BitVec.ofNat 64 (w.off + i)) := fun w hw' i hi ↦ by
    have f1 : w.r = 0 ∧ w.n = 8 ∧ ∃ y ∈ [2, 8, 9, 10, 11, 12, 13, 14, 15, 16], w.v = .var y := by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, _, by decide, rfl⟩
    obtain ⟨hr0, hn8, y, hy, hv'⟩ := f1
    have a1 := h2.at2.m.known w (show w ∈ c7102.words by simpa [c7102, Lay.cut] using hw') i (by omega)
    have a2 := h0.at2.m.known w (show w ∈ c6963.words by simpa [c6963, Lay.cut] using hw') i (by omega)
    rw [hr0, hv'] at a1 a2
    have a1 : st2.data.dmem.get? (g' 17 + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (g' y) i) := a1
    have a2 : st.data.dmem.get? (g 17 + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (g y) i) := a2
    rw [← hg17, a1, hg17, a2, gfix y hy]
  have tab : ∀ j < 12, j ≠ 0 → j ≠ 5 → ∃ w ∈ L.words, w.off = 8 * j + 8 := by decide
  have k2' : FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8), (40, 48), (96, 104)] st.data.dmem st2.data.dmem := fun i hi hr ↦ by
    have b1 := hr (0, 8) (by simp)
    have b2 := hr (40, 48) (by simp)
    have b3 := hr (96, 104) (by simp)
    by_cases h104 : 104 ≤ i
    · exact k2 i hi fun r hr' ↦ by rw [List.mem_singleton.mp hr']; exact .inr h104
    · obtain ⟨w, hw', ho⟩ := tab (i / 8) (by omega) (by omega) (by omega)
      have := same w hw' (i % 8) (Nat.mod_lt _ (by decide))
      rwa [ho, show 8 * (i / 8) + 8 + i % 8 = i + 8 by omega, slot8] at this
  refine cont st2 σ2 h2.at2.pc k1 ?_ ?_ ?_ (by omega) k2' k3 ((h2.at2.m.regs .r14 _ rfl).trans (f.g3.trans (by rw [hv]))) (hr.trans hr2)
  · exact (h2.at2.m.regs .rbp _ rfl).trans (f.g19.trans (by rw [hv]))
  · rw [show reg st2.data .rdi = g' 21 from h2.at2.m.regs .rdi _ rfl, f.g21, BitVec.toNat_ofNat, hwl]
    omega
  · have hmm : (p, 8 * qs.length) ∈ v.new := by rw [hnew]; exact List.mem_singleton_self _
    have hb := f.has
    rw [show v.p = p by rw [hv], hvn] at hb
    have hnw : NoWrap p (8 * qs.length) := h2.hp.noWrap hmm
    rw [← hgr]
    refine Has.usizes (fun j hj ↦ hb j (Nat.lt_of_lt_of_le hj hwn)) (fun i hi ↦ (h2.hp.byte hmm (inRange_lt (a := p) (by show i < 8 * qs.length; omega))).1) ?_
    unfold NoWrap at hnw ⊢
    omega

end

end

#guard_axioms sort_leaves

end ProverAsm.Whir.Rec.OpenFirst.Order
