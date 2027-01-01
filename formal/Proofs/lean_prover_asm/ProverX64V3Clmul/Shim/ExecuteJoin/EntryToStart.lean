import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverAsm.Contract.Prove.StartStaticsAt
import ProverAsm.Contract.Prove.FirstCall
import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Runtime.X64.OutFrame
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverAsm.Heavy

/-!
# `leanvm_prover_execute` up to its call of `start` (x86-64)

**`entry_to_start`**: `EntryToStart`. The code saves six registers, takes 920 bytes of stack and calls `start` with a slot of 296 bytes at RSP + 64, the input and the output. It writes its own stack only.

- `Call.same_image`: the image at the call is the one at the entry, as none of its bytes is on the stack.
- `Call.start_pre`: `start`'s precondition (`StartPreK`) there, from `Call.Legal`. Prove's entry has the same in `startPreK_entry`, for its own frame and a buffer in bytes.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowInitVtableLabel GPowTablesAt gPowBlocks)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped)
open ProverAsm.Runtime.Hrk (walk_run rets_ok wfRo_split word_written PathMaskAt)
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion)

set_option Elab.async false

/-- The entry. Region `0`: the frame of 976 bytes and the return address. -/
def entryS : SState := init [984] [(.rsp, .ptr 0 976)]

sym_walk wToStart := run ProverX64V3Clmul.Prove.LeanvmProverExecute.code ProverX64V3Clmul.Prove.LeanvmProverExecute.jumpTargets [12] 0 entryS

private theorem tables_in : Obj.In proveImageAll (.static (gPowTablesLabel, 56)) := by decide +kernel

private theorem hrk_setup : hrkObjs ⊆ setupObjs := by decide +kernel

private theorem mask_in : (".LCPI1124_0", 16) ∈ setupImage.reads := by decide +kernel

private theorem statics_sub [Kraken.Labels] : ∀ r ∈ ProverX64V3Clmul.Shim.staticRegions, r ∈ StartK.staticRegions := by
  intro r hr
  simp only [ProverX64V3Clmul.Shim.staticRegions, ProverX64V3Clmul.Shim.startRo, StartK.staticRegions, StartK.startRo, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

private theorem startRo_sub [Kraken.Labels] : ∀ r ∈ ProverX64V3Clmul.Shim.startRo, r ∈ StartK.startRo := fun r hr ↦ by
  simp only [ProverX64V3Clmul.Shim.startRo, StartK.startRo, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

section
variable [Host] {c : Call} {m : MachineData}

namespace Call

/-- A byte of the image is off the call. -/
theorem Legal.image_off (h : c.Legal) {q : BitVec 64} (hq : InRegions (imageRegions proveImageAll c.tb) q) : (c.m.dmem.get? q).isSome ∧ OffRun c.σ c.n 8 c.R c.buf c.cap c.m q := by
  obtain ⟨r, hr, hx⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨BarFix.mapped (h.image.held.held r hr).1 hx, (h.image.held.held r hr).2 q hx⟩
  · exact ⟨BarFix.mapped (h.image.held.cells r hr).1 hx, (h.image.held.cells r hr).2 q hx⟩

/-- **The image at a call of the entry's code**, which has changed the stack only. -/
theorem Legal.same_image (h : c.Legal) (hdown : ∀ q, scratchRet m c.S q → scratchRet c.m c.n q) (hk : NativeRustcX64.Kept c.m.dmem m.dmem)
    (hs : ∀ q, ¬ scratchRet c.m c.n q → m.dmem.get? q = c.m.dmem.get? q) : ImageHere proveImageAll c.S c.σ c.tb c.off m := by
  have same : ∀ r ∈ imageRegions proveImageAll c.tb, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = c.m.dmem.get? q := fun r hr q hq ↦
    hs q fun hx ↦ (h.image_off ⟨r, hr, hq⟩).2.2.2 (.inr (.inr (.inr hx)))
  refine ⟨setup_sub_all, h.image.imageLink h.execLink.path, h.image.file.of_same fun r hr ↦ same r (fixed_region hr), h.image.loader.of_same fun r hr ↦ same r (fixed_region hr),
    fun r hr ↦ ⟨fun i hi ↦ hk _ (h.image_off ⟨r, hr, inRange_add hi⟩).1, fun q hq ↦ ⟨(h.image_off ⟨r, hr, hq⟩).2.1, (h.image_off ⟨r, hr, hq⟩).2.2.1⟩⟩, fun q hq ↦ ?_,
    fun q hq hx ↦ (h.image_off hx).2.2.2 (.inr (.inr (.inr (hdown q hq))))⟩
  have h0 := h.kept.hole q hq
  by_cases hx : scratchRet c.m c.n q
  · obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact absurd h0 (ProverAsm.Runtime.not_none_of_some (h.run.1.2.2 i hi))
  · rw [hs q hx]
    exact h0

/-- **`start`'s precondition at its call** `m` in the entry's code. `hsp` to `hs`: the state there. -/
theorem Legal.start_pre (h : c.Legal) (hsp : rspOf m = rspOf c.m - BitVec.ofNat 64 entryFrame) (hdi : reg m .rdi = c.base + 64#64) (hsi : reg m .rsi = reg c.m .rdi) (hdx : reg m .rdx = reg c.m .rsi)
    (hdf : m.df = false) (hk : NativeRustcX64.Kept c.m.dmem m.dmem) (hs : ∀ q, ¬ scratchRet c.m c.n q → m.dmem.get? q = c.m.dmem.get? q) :
    StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap m ∧ PathMaskAt m.dmem := by
  have hrt := h.run
  have hroom := h.room.start
  have h1 := hrt.1.1
  have h2 := hrt.1.2.1
  have hS : c.S + entryFrame ≤ c.n := by unfold Call.S entryFrame at *; omega
  have hfr : entryFrame = 976 := rfl
  have hb : (rspOf m).toNat = (rspOf c.m).toNat - 976 := by rw [hsp]; exact toNat_sub_of_le (S := 976) (by omega)
  have hba : (c.base + 64#64).toNat = (rspOf c.m).toNat - 904 := by
    unfold Call.base
    rw [show rspOf c.m - 968#64 + 64#64 = rspOf c.m - 904#64 by bv_omega]
    exact toNat_sub_of_le (S := 904) (by omega)
  have hdown : ∀ q, scratchRet m c.S q → scratchRet c.m c.n q := fun q hq ↦ X64.OutFrame.scratchRet_callee hrt hS hsp hq
  have hres : ∀ q, InRange (c.base + 64#64) 296 q → scratchRet c.m c.n q ∧ ¬ scratchRet m c.S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega), hba] at hq
    rw [scratchRet_iff h1 h2, scratchRet_iff (by omega) (by omega), hb]
    omega
  have hgot : GotSlots c.σ m.dmem := by
    obtain ⟨g1, g2, g3⟩ := hrt.2.2.2.2.1
    exact ⟨fun l hl ↦ ⟨(g1 l hl).1.of_agree fun i hi ↦ hs _ (hrt.2.2.2.2.2 l hl i hi), (g1 l hl).2⟩, g2, g3⟩
  have hpre : RtPre c.rt c.S c.σ m := X64.OutFrame.rtpre_callee hrt hS hsp (NativeRustcX64.Kept.toRel hk) (c.rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ hs q fun hx ↦ hrt.2.2.2.1 q hx hq) hgot
  have hla := hpre.2.2.1
  have hI := h.same_image hdown hk hs
  have ha : (rspOf m).toNat % 16 = 8 := by have := h.align; omega
  -- a live block is off the stack
  have hnl : ∀ l ∈ c.σ.live, ∀ q, InRange l.1 l.2 q → ¬ scratchRet c.m c.n q := fun l hl q hq hx ↦
    Fragment.not_apart (hla.2.2 l hl).2.1 (by unfold NoWrap; rw [toNat_sub_of_le h1]; omega) hq hx (h.live l hl)
  have hn : NoWrap (addrOf gPowInitVtableLabel) 40 := h.image.link.noWrap (addrOf gPowInitVtableLabel, 40) (List.mem_append_left _ (read_fixed (buildVtables_mem initVt_mem.1)))
  have ht0 := h.kept.ready.tables
  have hblk : ∀ r ∈ gPowBlocks c.m.dmem, r ∈ c.σ.live := fun r hr ↦ gPow_live ht0 hr
  have hag : ProverX64V3Clmul.Shim.AgreeOn c.m.dmem m.dmem (StartK.staticsIn c.m.dmem) := fun r hr i hi ↦ hs _ fun hx ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · have hr' : r ∈ imageRegions proveImageAll c.tb := (staticRegions_image hr).elim fixed_region fun e ↦ e ▸ Obj.region (o := .static (gPowTablesLabel, 56)) tables_in
      exact (h.image_off ⟨r, hr', inRange_add hi⟩).2.2.2 (.inr (.inr (.inr hx)))
    · exact hnl r (hblk r hr) _ (inRange_add hi) hx
  have hcont : StartK.StaticsContent c.σ m.dmem := staticsContent_same (staticsContent_file h.image.link h.image.file ht0 hn) hag
  have hgb : gPowBlocks m.dmem = gPowBlocks c.m.dmem := StartK.gPowBlocks_congr fun i hi ↦ hag _ (List.mem_append_left _ StartK.tablesRegion_mem) i hi
  -- the image is off the call's objects
  have hrun : ∀ q, InRegions (imageRegions proveImageAll c.tb) q → ¬ InRange (c.base + 64#64) 296 q ∧ ¬ InRange (reg c.m .rsi) 32 q ∧ ¬ c.R q := fun q hq ↦
    have ho := (h.image_off hq).2.2.2
    ⟨fun hx ↦ ho (.inr (.inr (.inr (hres q hx).1))), fun hx ↦ ho (.inr (.inl hx)), fun hx ↦ ho (.inl hx)⟩
  have hstat : StartK.StartStatics c.σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m c.S) [(reg m .rdi, 296), (reg m .rdx, 32)] := by
    refine startStatics_here hI hcont hla hgot.2.1 (fun l hl q hq hx ↦ hnl l (hblk l (hgb ▸ hl)) q hq (hdown q hx)) fun o ho q hq ↦ ?_
    rw [hdi, hdx] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨fun hx ↦ (hrun q hx).1 hq, fun ⟨l, hl, hx⟩ ↦ hnl l (hblk l (hgb ▸ hl)) q hx (hres q hq).1⟩
    · refine ⟨fun hx ↦ (hrun q hx).2.1 hq, fun hx ↦ h.apart q (.inr (.inl hq)) (.inl (.inl (.inl (h.kept.ready.tablesMem q (hgb ▸ hx)))))⟩
  have hrnd' : RandomStatics m.dmem := by
    have e : ∀ o ∈ hrkObjs, ∀ n ≤ o.size, ∀ i < n, m.dmem.get? ((o.at c.tb).1 + BitVec.ofNat 64 i) = c.m.dmem.get? ((o.at c.tb).1 + BitVec.ofNat 64 i) :=
      fun o ho n hn i hi ↦ hs _ fun hx ↦ (h.image_off ⟨_, Obj.region (setupObj_in setup_sub_all (hrk_setup ho)), inRange_add (by rw [Obj.size_at]; omega)⟩).2.2.2 (.inr (.inr (.inr hx)))
    have e1 := e (.static (hrkAvail, 1)) (by decide +kernel) 1 (Nat.le_refl _)
    have e2 := e (.static (hrkInsecure, 1)) (by decide +kernel) 1 (Nat.le_refl _)
    have e3 := e (.static (hrkDevice, 8)) (by decide +kernel) 4 (by decide)
    obtain ⟨⟨v, hv, r1⟩, ⟨w, hw, r2⟩, r3⟩ := h.kept.ready.random
    exact ⟨⟨v, hv, r1.of_agree e1⟩, ⟨w, hw, r2.of_agree e2⟩, r3.imp (·.of_agree e3) (·.of_agree e3)⟩
  have hro : ∀ p, InRegions (startWrites c.tb) p → ∀ r ∈ StartK.startRo, ¬ InRange r.1 r.2 p := fun p ⟨w, hw, hp⟩ r hr hq ↦ startWrites_fixed hI.link (startRo_fixed r hr) hw hq hp
  have outOff : ∀ i < 32, ¬ scratchRet c.m c.n (reg c.m .rsi + BitVec.ofNat 64 i) ∧ ¬ c.σ.own (reg c.m .rsi + BitVec.ofNat 64 i) := fun i hi ↦ (h.out _ (inRange_add hi)).2
  have hstrict : Mapped m.dmem (reg c.m .rsi) 32 := by
    obtain ⟨-, -, o3, o4, -⟩ := h.output
    intro i hi
    refine hk _ ?_
    by_cases h16 : i < 16
    · have hw := (o3.2 (i / 8) (by simp; omega)).2.1 (i % 8) (by simp [leBytes]; omega)
      rw [addr_add, show 8 * (i / 8) + i % 8 = i by omega] at hw
      rw [hw]
      rfl
    · have := o4 (i - 16) (by omega)
      rwa [at', addr_add, show 16 + (i - 16) = i by omega] at this
  have hresW : NoWrap (c.base + 64#64) 296 := by unfold NoWrap; omega
  have hst1 : ProverX64V3Clmul.Shim.StartStatics c.σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m c.S) [(reg m .rdi, 296), (reg m .rdx, 32)] := by
    obtain ⟨-, s2, s3, s4⟩ := hstat
    have sub : ∀ {r}, r ∈ ProverX64V3Clmul.Shim.staticRegions ++ StartK.staticsIn m.dmem → r ∈ StartK.staticsIn m.dmem := fun hr ↦
      (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (statics_sub _ hr)) id
    have old : ∀ {d}, StartK.StaticsContent c.σ d → ProverX64V3Clmul.Shim.StaticsContent c.σ d := fun ⟨c1, c2, c3, c4, c5, c6, c7, _, c8, c9, c10, c11, c12⟩ ↦ ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
    exact ⟨old hcont, StartK.staticsIn m.dmem, fun d' e ↦ old (s2 d' fun r hr ↦ e r (List.mem_append_right _ hr)), fun r hr ↦ s3 r (sub hr), fun r hr ↦ (s4 r (List.mem_append_left _ (statics_sub r hr))).2⟩
  refine ⟨⟨⟨hpre, hdf, ?_, ?_, fun o ho ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_, hst1, fun p hp ↦ ?_⟩, hstat, hro, ⟨keysPre_here hI hstat hrnd' ha, tailPre_here hI hla (fun l hl ↦ ?_) ha, fun p ⟨r, hr, hq⟩ ↦ ?_⟩⟩, ?_⟩
  · rw [hsi]
    exact InputAt.congr h.input fun p hp ↦ hs p (h.areas p hp).2.2.1
  · rw [hdx]
    obtain ⟨o1, o2, o3, o4, o5⟩ := h.output
    refine OutputAt.congr ⟨o1, o2, o3, o4, fun h0 ↦ ?_⟩ hk fun i hi ↦ hs _ (outOff i (by omega)).1
    obtain ⟨b1, -, b3, b4⟩ := o5 h0
    exact ⟨b1, Nat.mod_one _, fun i hi ↦ b3 i (by omega), by unfold NoWrap at b4 ⊢; omega⟩
  · rw [hdi, hdx] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨fun i hi ↦ hk _ (stackOk_mapped hrt.1 (hres _ (inRange_add hi)).1), hresW, fun i hi ↦ ⟨fun hx ↦ hrt.2.2.2.1 _ (hres _ (inRange_add hi)).1 hx, (hres _ (inRange_add hi)).2⟩⟩
    · exact ⟨hstrict, h.outWrap, fun i hi ↦ ⟨(outOff i hi).2, fun hx ↦ (outOff i hi).1 (hdown _ hx)⟩⟩
  · rw [hdi, hdx]
    exact ProverAsm.Runtime.Hrk.apart_of_off (by decide) (by decide) hresW h.outWrap fun i hi hin ↦ (h.out _ hin).2.1 (hres _ (inRange_add hi)).1
  · rw [hdi]
    exact fun l hl i hi hx ↦ hrt.2.2.2.2.2 l hl i hi (hres _ hx).1
  · rw [hdx]
    exact fun l hl i hi hx ↦ h.got _ (.inr (.inl hx)) l hl i hi (by unfold InRange; simp)
  · obtain ⟨a1, -, a3, a4⟩ := h.areas p hp
    rw [hdi, hdx]
    exact ⟨a4, fun hx ↦ a3 (hdown p hx), fun hx ↦ a3 (hres p hx).1, a1⟩
  · obtain ⟨r, hr, hq⟩ := hp
    have hr' := startWrites_region (tb := c.tb) hr
    have hb' := hI.byte hr' hq
    have ho := hrun p ⟨r, hr', hq⟩
    rw [hdi, hdx]
    exact ⟨hb'.2.1, hb'.2.2.2.1, ho.1, ho.2.1, ho.2.2, hb'.2.2.1, fun w hw ↦ hro p ⟨r, hr, hq⟩ w (startRo_sub w hw)⟩
  · have hm := hla.2.2 l hl
    exact Fragment.apart_of_disjoint hm.2.2.2.2.1 (Nat.succ_pos _) hm.2.1 (by unfold NoWrap; rw [toNat_sub_of_le (by omega), hb]; omega) fun q hq hx ↦ hnl l hl q hq (hdown q hx)
  · have hf := hrkReads_fixed setup_sub_all r hr
    have ho := hrun p ⟨r, fixed_region hf, hq⟩
    rw [hdi, hdx]
    exact ⟨fun ⟨w, hw, hp⟩ ↦ startWrites_fixed hI.link hf hw hq hp, ho.1, ho.2.1⟩
  · have hm : (addrOf ".LCPI1124_0", 16) ∈ imageRegions proveImageAll c.tb := fixed_region (reads_fixed (setup_sub_all.reads mask_in))
    exact fun i hi ↦ (hs _ fun hx ↦ (h.image_off ⟨_, hm, inRange_add hi⟩).2.2.2 (.inr (.inr (.inr hx)))).trans (h.mask i hi)

end Call

/-- **The entry's code up to the call of `start`.** -/
theorem entry_to_start : EntryToStart := by
  intro c k hAll hp hc
  have hrt := hc.run
  have hroom := hc.room.start
  have h1 := hrt.1.1
  have h2 := hrt.1.2.1
  have hS : 976 ≤ c.n := by unfold entryFrame at hroom; omega
  have hb : (rspOf c.m - 976#64).toNat = (rspOf c.m).toNat - 976 := toNat_sub_of_le (S := 976) (by omega)
  have hmine : ∀ i < 984, scratchRet c.m c.n (rspOf c.m - 976#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  let env : Env := Env.ofMachine c.m [(rspOf c.m - 976#64, 984)] (fun _ ↦ 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : env.WFRo := wfRo_split [(rspOf c.m - 976#64, 984)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ stackOk_mapped hrt.1 (hmine i hi), by show (rspOf c.m - 976#64).toNat + 984 ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hm0 : Match env entryS c.m := match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp wToStart hwf (rets_ok (j := 12) rfl rfl) (hp.label (j := 0) rfl) hm0 [(0, 0, 976)] (fun lf hlf ↦ ?_) fun lf hlf st g hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · heavy_decide
  obtain ⟨hm, -, hpc, hret⟩ := g
  have hk : NativeRustcX64.Kept c.m.dmem st.data.dmem := hk
  have hsame : ∀ q, ¬ InRange (rspOf c.m - 976#64) 976 q → st.data.dmem.get? q = c.m.dmem.get? q := fun q hq ↦ hs q fun ⟨x, hx, b, sz, hb', h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    cases hb'
    refine hq ?_
    rw [Sym.inRange_iff (by omega)]
    simp only at h3 h4
    omega
  have hfr : ∀ q, InRange (rspOf c.m - 976#64) 976 q → InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega)] at hq
    rw [Sym.inRange_iff (by rw [toNat_sub_of_le h1]; omega), toNat_sub_of_le h1]
    omega
  have hsub : ∀ q, InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → scratchRet c.m c.n q := fun q hq ↦ Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  have hsp : rspOf st.data = rspOf c.m - BitVec.ofNat 64 entryFrame := (hm.regs .rsp (.ptr 0 0) (by heavy_decide)).trans (BitVec.add_zero _)
  have hdi : reg st.data .rdi = c.base + 64#64 := (hm.regs .rdi (.ptr 0 72) (by heavy_decide)).trans (by show rspOf c.m - 976#64 + 72#64 = rspOf c.m - 968#64 + 64#64; bv_omega)
  have hsi : reg st.data .rsi = reg c.m .rdi := hm.regs .rsi (.reg .rdi) (by heavy_decide)
  have hdx : reg st.data .rdx = reg c.m .rsi := hm.regs .rdx (.reg .rsi) (by heavy_decide)
  have hst := hc.start_pre hsp hdi hsi hdx (hm.df.trans hc.df) hk fun q hq ↦ hsame q fun h ↦ hq (hsub q (hfr q h))
  refine .done _ { pc := hpc, slot := hdi, input := hsi, output := hdx, same := fun q hq ↦ hsame q fun h ↦ hq (hfr q h), mapped := hk, pre := hst.1, mask := hst.2
                   frame := { rsp := hsp, ret := hret, saved := fun s hs' ↦ ?_, back := fun q hq ↦ hsame q fun h ↦ ?_ } }
  · have word : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 984 → (∀ i < 8, findWrite 0 (o + i) wToStart.S0.mem = some (.reg r, i)) → ProverAsm.Runtime.WordAt st.data.dmem (rspOf c.m - 976#64 + BitVec.ofNat 64 o) 8 (reg c.m r).toNat := fun o r ho hw ↦
      word_written hm (b := rspOf c.m - 976#64) (sz := 984) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have at_ : ∀ {o j : Nat}, o = 976 - j → j ≤ 976 → rspOf c.m - 976#64 + BitVec.ofNat 64 o = rspOf c.m - BitVec.ofNat 64 j := fun h hj ↦ by subst h; bv_omega
    simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact at_ (o := 968) (j := 8) rfl (by decide) ▸ word 968 .rbp (by decide) (by heavy_decide)
    · exact at_ (o := 960) (j := 16) rfl (by decide) ▸ word 960 .r15 (by decide) (by heavy_decide)
    · exact at_ (o := 952) (j := 24) rfl (by decide) ▸ word 952 .r14 (by decide) (by heavy_decide)
    · exact at_ (o := 944) (j := 32) rfl (by decide) ▸ word 944 .r13 (by decide) (by heavy_decide)
    · exact at_ (o := 936) (j := 40) rfl (by decide) ▸ word 936 .r12 (by decide) (by heavy_decide)
    · exact at_ (o := 928) (j := 48) rfl (by decide) ▸ word 928 .rbx (by decide) (by heavy_decide)
  · rw [Sym.inRange_iff (by omega)] at h hq
    omega

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.entry_to_start
