module

public import ProverAsm.Whir.Rec.Commit.State
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverX64V3Clmul.DropGlue.Contract
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Kit.Objects

/-!
# A call of a drop glue (x86-64)

`glue_step`: from the entry of a drop glue (`GlueSpecH`) whose value is in the frame, and that frees held blocks, to its return: these blocks are gone, the others stay. `glue_mid`: the same over a stretch (`Mid`).
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverX64V3Clmul.DropGlue (GlueSpecH GluePre GluePost)
open ProverAsm.Whir.Rec.Commit (Mid)

set_option linter.unusedSectionVars false

public section

theorem erase_other {b : BitVec 64 × Nat} : ∀ {ds l : List (BitVec 64 × Nat)}, b ∉ ds → (b ∈ ds.foldl (fun l b ↦ l.erase b) l ↔ b ∈ l)
  | [], _, _ => Iff.rfl
  | _ :: _, _, h => (erase_other (fun hx ↦ h (List.mem_cons_of_mem _ hx))).trans (List.mem_erase_of_ne fun e ↦ h (e ▸ List.mem_cons_self))

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own bl : List (BitVec 64 × Nat)} {F o size : Nat} {st s0 : MachineState} {R : MachineState → Prop}
  {entry : Label} {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List (BitVec 64 × Nat)}

/-- **A call of a drop glue** whose value is at word `o` of the frame. -/
theorem glue_step (hg : GlueSpecH entry size ok free reads rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines (bl ++ own) st.data) (hS : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : Sr + (F + 8) ≤ S) (hdi : reg st.data .rdi = slot m0 F o) (ho : o + size ≤ F)
    (hok : ok st.data.dmem (slot m0 F o)) (hfr : bl.map (·.1) = free st.data.dmem (slot m0 F o)) (hrd : ∀ r ∈ reads st.data.dmem (slot m0 F o), ∃ b ∈ bl, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2)
    (hpc : st.pc = Kraken.label! entry) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines own st'.data → FrSame m0 F (F + 8 + 8) [] st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h3 := H.sub (n := F) (by omega)
  have hlk := hk.la
  have hnd := own_nodup hk.own hk.la
  obtain ⟨hn1, hn2, hn3⟩ := List.nodup_append.mp hnd
  have hm : ∀ b ∈ bl, b ∈ bl ++ own := fun b hb ↦ List.mem_append_left _ hb
  have hlv : ∀ b ∈ bl, b ∈ σ'.live := fun b hb ↦ hk.own.live b (hm b hb)
  have e1 : (slot m0 F o).toNat = (rspOf m0).toNat - F + o := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by omega), h3]
  have slt : ∀ i < size, slot m0 F o + BitVec.ofNat 64 i = slot m0 F (o + i) := fun i _ ↦ by unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnoS : ∀ i < size, ¬ scratchRet st.data Sr (slot m0 F (o + i)) := fun i hi hx ↦ by
    have := H.stk.mp (hk.callee_ret H (by omega) hn hx)
    have h4 : (rspOf st.data).toNat = (rspOf m0).toNat - (F + 8) := by rw [hk.rsp, H.sub (by omega)]
    unfold scratchRet at hx
    have h5 : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (F + 8) - Sr := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h6 : (slot m0 F (o + i)).toNat = (rspOf m0).toNat - F + (o + i) := by
      unfold slot
      rw [toNat_add_ofNat _ _ (by omega), h3]
    rw [inRange_iff (by rw [h5]; omega), h5] at hx
    omega
  have hsl : ∀ i < size, _ := fun i (hi : i < size) ↦ slot_cases H hA (F := F) (by omega) (o := o + i) (by omega)
  have hpre : GluePre rt Sr σ' [(slot m0 F o, size)] (free st.data.dmem (slot m0 F o)) (reads st.data.dmem (slot m0 F o)) bl st.data := by
    refine ⟨hk.rtPre H (by omega) hn, hk.rule H h16 (by omega), fun q hq ↦ ?_, fun q hq l hl i hi hx ↦ ?_, hfr, hn1, fun b hb ↦ ⟨hlv b hb, (hlk.2.2 b (hlv b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ⟨fun q hq hx ↦ ?_, fun hx ↦ ?_⟩, hrd⟩
    · obtain rfl := List.mem_singleton.mp hq
      refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [e1]; omega, fun i hi ↦ ?_⟩
      · rw [slt i hi]
        exact hk.stk_map H ((hsl i hi).2.2 (by omega))
      · rw [slt i hi]
        exact ⟨fun hx ↦ hk.still_rt (H.still ((hsl i hi).2.2 (by omega))) (.inl hx), hnoS i hi⟩
    · obtain rfl := List.mem_singleton.mp hq
      obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
      have hj : j < size := hj
      refine H.rt.2.2.2.2.2 l hl i hi ?_
      rw [e]
      show scratchRet m0 S (slot m0 F o + BitVec.ofNat 64 j)
      rw [slt j hj]
      exact (hsl j hj).2.2 (by omega)
    · obtain rfl := List.mem_singleton.mp hq
      obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
      have hj : j < size := hj
      refine hk.own_stk H (hm b hb) (inRange_lt' hi) ?_
      rw [e]
      show scratchRet m0 S (slot m0 F o + BitVec.ofNat 64 j)
      rw [slt j hj]
      exact (hsl j hj).2.2 (by omega)
    · exact hk.own_stk H (hm b hb) (inRange_lt' hi) (stk_ret H (hk.callee_ret H (by omega) hn hx))
  refine lib_step (hg σ' bl) hpc ⟨by rw [hdi]; exact hok, by rw [hdi]; exact hpre⟩ hr fun st' p1 p2 p3 _ p5 ↦ ?_
  obtain ⟨⟨σ'', hR, hlive, hdf⟩, -⟩ := p3
  have hsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [p2, hk.rsp, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 F = x
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
    bv_omega
  have hno : ∀ b ∈ own, b ∉ bl := fun b hb hx ↦ hn3 b hx b hb rfl
  have how : ∀ b ∈ own, b ∈ bl ++ own := fun b hb ↦ List.mem_append_right _ hb
  classical
  refine cont st' σ'' p1 (hk.rtCall (old := bl) (new := bl.filter (· ∈ σ''.live)) H (by omega) hn hR hsp hdf (fun b ↦ ?_) (fun b hb ↦ .inl (hm b hb))
    (fun q ⟨b, hb, hq⟩ ↦ .inr (.inr ⟨b, hm b hb, hq⟩)) (fun q hq _ ↦ hq) (fun q hq ↦ hq) (fun b hb ↦ .inl (hm b (List.mem_filter.mp hb).1)) (fun b hb ↦ .inl ⟨how b hb, hno b hb⟩) hn2)
    (frSame_rt H hA hk hn hR fun i hi ⟨b, hb, hq⟩ ↦ ?_)
    (ownSame_cons (ps_same_rt H hk hS hn hR fun q hq ⟨b, hb, hw⟩ ↦ hk.own_ps H (hm b hb) hw hq)
      (ownSame_rt H hk (by omega) hn hR how fun b hb q hq ⟨c, hc, hw⟩ ↦ hno b hb (live_eq hlk (hk.own.live b (how b hb)) (hlv c hc) hq hw ▸ hc))) hR.1.1 p5
  · by_cases he : b ∈ bl
    · simp [he]
    · have e : b ∈ σ''.live ↔ b ∈ σ'.live := by rw [hlive]; exact erase_other he
      simp [he, e]
  · have hst := (slot_cases H hA (F := F) (by omega) hi).1
    exact ((hk.own_src (hm b hb) hq).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩).elim

/-- **The same over a stretch.** -/
theorem glue_mid (hg : GlueSpecH entry size ok free reads rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {d1 : DataMem} {own1 : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines (bl ++ own) L st.data) (hsub : ∀ x ∈ own1, x ∈ own)
    (hdi : reg st.data .rdi = fr m0 o) (ho : o + size ≤ recFrame)
    (hok : ok st.data.dmem (fr m0 o)) (hfr : bl.map (·.1) = free st.data.dmem (fr m0 o)) (hrd : ∀ r ∈ reads st.data.dmem (fr m0 o), ∃ b ∈ bl, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2)
    (hpc : st.pc = Kraken.label! entry) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine glue_step hg H hA hM.kept (by decide) (by decide) hSr hdi ho hok hfr hrd hpc hr fun st' σ'' h1 h2 h3 h4 h5 h6 ↦ cont st' σ'' ⟨⟨h2, ?_, hM.same.trans (h4.sub fun x hx ↦ List.mem_cons_of_mem _ (hsub x hx)), hsub⟩,
      fun q hq ↦ (h4 _ List.mem_cons_self q hq).trans (hM.state q hq)⟩ h1 h5 h6
  have := hM.frame.trans h3
  rwa [List.append_nil] at this

#guard_axioms glue_mid

end

end ProverAsm.Whir.Rec.Kit
