import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Kit
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Calls
import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Flushes
import ProverAsm.Contract.Prove.TablesImage
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The stretch from the commitment to the bus: the verifier's functions

`Nw.tables`: the call of `layout::tables`, whose result's blocks are the stretch's. `Nw.flushes`: the drop of a table's `Flushes`. `Nw.names`: `bcmp` of a name with the three bytes `cnt`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Bus.X64.LayoutTables (TablesAt TablesShape FlushesAt FlushesShape NewBlocks)
open ProverAsm.Contract.Prove.EntryImage (TablesImagePre TablesImagePost TablesImageTo)
open ProverAsm.Model.Layout.Verifier (tablesRs FlushesRs)

set_option linter.unusedSectionVars false

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Xs' : List (BitVec 64 × Nat)} {d0 : DataMem} {k f n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A range of the frame is the caller's** at a call: data memory, none of the runtime's, off the callee's stack, and no GOT slot. -/
theorem frame_object (h : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' own st.data) (hSr : Sr + 2888 + 112 ≤ S) {o z : Nat} (ho : o + z ≤ 2888) (h0 : 0 < z) :
    NoWrap (fr m0 o) z ∧ ∀ q, InRange (fr m0 o) z q → (∃ o' < 2888, q = fr m0 o' ∧ o ≤ o' ∧ o' < o + z) ∧ (st.data.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ scratchRet st.data Sr q ∧ GotApart q 1 := by
  have h1 := H.rsp
  have h2 := H.wide
  obtain ⟨w, hr⟩ := frame_range H ho h0
  refine ⟨w, fun q hq ↦ ?_⟩
  obtain ⟨o', h3, rfl, h4, h5⟩ := hr q hq
  have h6 := H.xgf_nat (o := o') (by omega)
  have hm : Mine S rw own m0 (fr m0 o') := .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  have hx := h.mine H (by omega) hm
  refine ⟨⟨o', h3, rfl, h4, h5⟩, ?_, fun hx' ↦ hx.2.1 (.inl hx'), fun hx' ↦ ?_, fun l hl i hi hq' ↦ hx.2.2.1 l hl i hi (ProverAsm.Commit.X64.Keep.eq_of_inRange_one hq').symm⟩
  · exact Option.isSome_iff_ne_none.mpr fun hn ↦ hx.2.1 (.inr (.inl (by rw [hn]; rfl)))
  · have e : (rspOf st.data).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
    have e1 : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf st.data).toNat - Sr := Fragment.sub_toNat (by omega)
    have := (inRange_iff (show NoWrap (rspOf st.data - BitVec.ofNat 64 Sr) (Sr + 8) by unfold NoWrap; omega)).mp hx'
    omega

/-- **The call of a function that takes back the held blocks `gv`**, which writes no memory of the caller. -/
theorem Nw.gives {l : Label} {gv Ys : List (BitVec 64 × Nat)} {o z : Nat} {Pre : RtState → MachineData → Prop} (hc : ProverAsm.Bus.X64.LayoutOf.Fn.CTo (fun _ ↦ False) rt Sr l (fun m ↦ [(reg m .rdi, z)]) (fun _ ↦ []) gv Pre fun _ came _ ↦ came = [])
    (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hp : Xs.Perm (gv ++ Ys)) (hpc : st.pc = Kraken.label! l) (hdi : reg st.data .rdi = fr m0 o) (ho : o + z ≤ 2888) (h0 : 0 < z) (pre : Pre σ' st.data)
    (cont : ∀ st' σ'' own'', Now 2936 Ys σ'' own'' st' → After m0 rw s0 st l [] (own.filter (· ∉ gv)) st' → OwnSame (Ys ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := N.kept
  have hq := (hp.append_right own0).nodup_iff.mp N.nd
  rw [List.append_assoc] at hq
  have hgo : ∀ b ∈ gv, b ∈ own := fun b hb ↦ N.mem b (List.mem_append_left _ (hp.mem_iff.mpr (List.mem_append_left _ hb)))
  have hkeep : ∀ b ∈ Ys ++ own0, b ∈ own.filter (· ∉ gv) := fun b hb ↦ List.mem_filter.mpr
    ⟨N.mem b (by rw [(hp.append_right own0).mem_iff, List.append_assoc]; exact List.mem_append_right _ hb), by simpa using fun hx ↦ (List.nodup_append.mp hq).2.2 b hx b hb rfl⟩
  have hlive : σ'.live.Nodup := BusTables.live_nodup h.la
  obtain ⟨w, hfr⟩ := frame_object H h hSr ho h0
  have hr1 : ∀ q, scratchRet st.data Sr q → scratchRet m0 S q := fun q hx ↦ stk_ret H (h.callee_ret H (by have := H.wide; omega) (by omega) hx)
  refine callee_step H (E := fun _ ↦ False) (Q := fun m' ↦ ∃ σ2 came, ProverAsm.Bus.X64.LayoutOf.Body.Eff rt Sr σ' σ2 (InRegions []) gv came st.data m' ∧ came = []) hSr h hpc (fun hrt hr ↦ ?_) N.reach (fun _ _ hx ↦ hx.elim)
    fun m' ⟨σ2, came, E, e⟩ ↦ ?_
  · have := hc σ' st.data ⟨⟨hrt, hr.2, hr.1, ?_, ?_, List.pairwise_singleton _ _, ?_⟩, pre⟩
    · rw [← hpc] at this
      exact this
    · refine ⟨σ'.live.filter (· ∉ gv), (List.perm_ext_iff_of_nodup hlive (List.nodup_append.mpr ⟨(List.nodup_append.mp hq).1, hlive.filter _, fun a ha b hb e ↦ ?_⟩)).mpr fun b ↦ ?_⟩
      · subst e
        simp [ha] at hb
      · by_cases hb : b ∈ gv
        · simp [hb, h.own.live b (hgo b hb)]
        · simp [hb]
    · intro b hb
      rw [List.mem_singleton.mp hb]
      simp only [hdi]
      refine ⟨h0, w, fun a ha ↦ ?_⟩
      obtain ⟨-, a1, a2, a3, a4⟩ := hfr a ha
      exact ⟨a1, a2, a3, fun l hl i hi e ↦ a4 l hl i hi (by rw [e]; exact ProverAsm.Runtime.inRange_self (by decide))⟩
    · rintro a ⟨b, hb, ha⟩
      have := h.own_stk H (hgo b hb) ha
      refine ⟨fun hx ↦ this (hr1 a hx), ?_⟩
      rintro ⟨r, hr, hx⟩
      rw [List.mem_singleton.mp hr] at hx
      simp only [hdi] at hx
      obtain ⟨⟨o', ho', rfl, -⟩, -⟩ := hfr a hx
      exact this (H.xslot_stk (by omega))
  · subst e
    obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, hsv, hdf, hh, ⟨rest, p1, p2⟩, -⟩ := E
    have hnd := p1.nodup_iff.mp hlive
    refine ⟨σ2, InRegions gv, InRegions gv, fun _ ↦ False, gv, [], own.filter (· ∉ gv), own.filter (· ∉ gv), [], ⟨⟨hsv, f1⟩, f2, f3, f4.mono fun q hx ↦ ?_, f5, f6⟩, hh, hdf, fun b ↦ ?_, hgo, fun b hb ↦ by simpa using hb, fun q hq ↦ .inl hq,
      fun q hq _ ↦ hq, fun q hq ↦ hq, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl (by simpa using hb), (own_nodup h).filter _, fun st' e hk A _ ↦ ?_⟩
    · rcases hx with hx | (hx | ⟨_, hx, -⟩) | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact absurd hx List.not_mem_nil
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr hx))
    · rw [p2.mem_iff, p1.mem_iff, List.nil_append]
      refine ⟨fun hb ↦ .inl ⟨List.mem_append_right _ hb, fun hx ↦ (List.nodup_append.mp hnd).2.2 b hx b hb rfl⟩, ?_⟩
      rintro (⟨hb, hx⟩ | hb)
      · exact (List.mem_append.mp hb).resolve_left hx
      · exact absurd hb List.not_mem_nil
    · subst e
      exact cont st' σ2 _ (N.after A hk (List.nodup_append.mp hq).2.1 hkeep (fun b hb ↦ hkeep b (List.mem_append_right _ hb)) rfl) A fun b hb ↦ A.blocks b (hkeep b hb)

/-- **The call of `tables`**, whose result is at 480. -/
theorem Nw.tables (ht : TablesImageTo AllocStop rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (E : Ends s0 k R) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! tablesL) (hdi : reg st.data .rdi = fr m0 480)
    (pre : RtPre rt Sr σ' st.data → CallRule st.data → TablesImagePre rt Sr σ' st.data)
    (cont : ∀ st' σ'' own'' (s : TablesShape), Now 2936 (s.blocks ++ Xs) σ'' own'' st' → After m0 rw s0 st tablesL [(480, 504)] own st' → OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem → TablesAt st'.data.dmem (fr m0 480) tablesRs s → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h := N.kept
  obtain ⟨-, hfr⟩ := frame_object H h hSr (o := 480) (z := 24) (by omega) (by omega)
  refine callee_step H (E := AllocStop) (Q := TablesImagePost rt Sr σ' st.data) hSr h hpc (fun hrt hr ↦ ?_) N.reach (fun st' hr he ↦ .done _ (E.stop tablesL (by simp) st st' N.reach hpc hr (.of_stop he))) fun m' ⟨σ2, s, hp, hg, hT, ⟨n1, n2, n3⟩, hdf, hh⟩ ↦ ?_
  · have := ht σ' st.data (pre hrt hr)
    rw [show Kraken.label! ProverAsm.Bus.X64.LayoutTables.tablesLabel = st.pc from hpc.symm] at this
    exact this
  · rw [hdi] at hp hT
    have hnd := n3.nodup_iff.mp (BusTables.live_nodup hp.2.2.1)
    obtain ⟨d1, -, d3⟩ := List.nodup_append.mp hnd
    have src : ∀ b ∈ s.blocks, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone := fun b hb q hq ↦ by
      have := ((n1 b hb).2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ hx.resolve_right id
    have hn : (s.blocks ++ own).Nodup := List.nodup_append.mpr ⟨d1, own_nodup h, fun a ha b hb ↦ d3 a ha b (h.own.live b hb)⟩
    refine ⟨σ2, _, fun _ ↦ False, fun _ ↦ False, [], s.blocks, s.blocks ++ own, own, [(480, 504)], hp, hh, hdf, fun b ↦ by rw [n3.mem_iff, List.mem_append]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ ⟨hb, List.not_mem_nil⟩,
      fun q hq ↦ ?_, fun q hq hx ↦ ?_, fun _ hx ↦ hx.elim, fun b hb q hq ↦ (src b hb q hq).imp_right .inl, fun b hb ↦ (List.mem_append.mp hb).symm.imp_left fun h ↦ ⟨h, List.not_mem_nil⟩, hn, fun st' e hk A _ ↦ ?_⟩
    · obtain ⟨⟨o', h1, h2, h3, h4⟩, -⟩ := hfr q hq
      exact .inr (.inl ⟨o', h1, h2, _, List.mem_singleton_self _, h3, by simpa using h4⟩)
    · obtain ⟨-, h1, h2, -⟩ := hfr q hq
      rcases hg q hx with hx | hx
      · exact absurd hx h2
      · exact absurd hx (ProverAsm.Runtime.not_none_of_some h1)
    · subst e
      have hm : ∀ b ∈ s.blocks ++ Xs ++ own0, b ∈ s.blocks ++ own := fun b hb ↦ by
        rw [List.append_assoc] at hb
        exact List.mem_append.mpr ((List.mem_append.mp hb).imp_right (N.mem b))
      refine cont st' σ2 _ s (N.after A hk ?_ hm (fun b hb ↦ N.mem b (List.mem_append_right _ hb)) rfl) A (fun b hb ↦ A.blocks b (N.mem b hb)) hT
      rw [List.append_assoc]
      exact List.nodup_append.mpr ⟨d1, N.nd, fun a ha b hb ↦ (List.nodup_append.mp hn).2.2 a ha b (N.mem b hb)⟩

/-- **The drop of a table's `Flushes`**, at 528. -/
theorem Nw.flushes {kf k2 : Nat} (hp1 : Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code kf) (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hfree : FreeSpec rt Sr) (hSr : Sr + 144 + 2888 + 112 ≤ S)
    (N : Now 2944 Xs σ' own st) {Ys : List (BitVec 64 × Nat)} {fl : FlushesRs} {s : FlushesShape} (hp : Xs.Perm (s.blocks ++ Ys)) (hpc : st.pc = Kraken.label! flushesL) (hdi : reg st.data .rdi = fr m0 528)
    (hF : FlushesAt st.data.dmem (fr m0 528) fl s) (hne : ∀ r ∈ fl.push ++ fl.pull, r.length ≠ 0)
    (cont : ∀ st' σ'' own'' kp, Now 2936 Ys σ'' own'' st' → After m0 rw s0 st flushesL [] kp st' → OwnSame (Ys ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨b1, r1, q1⟩ := ProverAsm.Bus.X64.LayoutOf.Tail.rowsE_of hF.1
  obtain ⟨b2, r2, q2⟩ := ProverAsm.Bus.X64.LayoutOf.Tail.rowsE_of hF.2
  refine Nw.gives H (Sr := Sr + 144) (o := 528) (ProverAsm.Bus.X64.LayoutOf.Tail.FlushesDrop.flushesTo (Stp := fun _ ↦ False) hp1 hp2 hfree (Nat.le_refl _) fl.push fl.pull b1 b2 hne) hSr N (hp.trans (List.Perm.append_right _ (q1.append q2).symm)) hpc hdi
    (by omega) (by omega) ⟨by rw [hdi]; exact r1, by rw [hdi]; exact r2⟩ fun st' σ'' own'' N' A O ↦ cont st' σ'' own'' _ N' A O

end

#guard_axioms Nw.tables
#guard_axioms Nw.flushes

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
