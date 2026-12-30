module

public import ProverAsm.Layout.X64.Build.S4.FillCall
public import ProverAsm.Layout.X64.Build.S4.FreedStart
public import ProverAsm.Contract.Prove.ColdPast
public import ProverAsm.Layout.TableFill.ColdSpec
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Heavy

/-!
# A fill's call in a process with no pool (x86-64)

- `ColdIn`: the build's start in a process with no pool;
- `ColdIn.not_obj`: what a fill reads is in none of the objects that the pool's setup writes;
- `ColdIn.fill`: the call of table `t`'s fill has what the fill's contract asks of such a process (`ColdFill`);
- `ColdIn.before`: the state in the fill at the setup's call is a state of the build before the setup
  (`BeforeSetup`), with the steps' lanes gone and the dispatcher's line of that time.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.TableFill (poolObjs ColdFill PoolMade)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The build's start in a process with no pool**, `n` threads detected: the facts of the run at 118, the process as
the pool's setup takes it, and the bytes that the build is given off the image. -/
structure ColdIn [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (off : Nat) (prog : LeanIsaProgram)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (n : Nat) (pool wp : BitVec 64)
    (line0 : BitVec 64 × Nat) (m0 : MachineData) : Prop where
  start : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp (coldScratch tb off line0) m0
  cold : ColdAt proveImage rt σ0 tb off line0 m0
  link : ImageLink proveImage tb
  reads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)
  lt : n < 2 ^ 64

end

public section

variable [Host] {rt : Runtime} {S Sf Si : Nat} {σ0 σ σ1 σ' : RtState} {tb : BitVec 64} {off n cd t : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {pool wp0 p wp : BitVec 64} {line0 : BitVec 64 × Nat} {m0 m me d : MachineData} {Q : BitVec 64 × BitVec 64}
  {wins : Array Win} {bP : Bufs} {l : Nat → BitVec 64 × Nat} {ba : BufAddrs} {g : Nat → BitVec 64} {q : BitVec 64}
  {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop}

private theorem img_all : imageRegions proveImage tb ⊆ imageList tb := fun _ hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (prove_sub_all.all hr)
  · exact List.mem_append_right _ (prove_sub_all.cells tb hr)

omit [Host] in
private theorem objs_ne : ∀ o ∈ poolObjs, o ∈ setupObjs ∧ o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    o ≠ .static (gPowTablesLabel, 56) := by decide +kernel

/-- **What the build reads is in no object that the pool's setup writes**: its frame, a byte that the runtime could
give, the build's regions, `TABLES` and its buffers. -/
theorem ColdIn.not_obj (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0)
    (hq : InRange (rspOf m0) 2888 q ∨ LooseA σ0 1 (coldScratch tb off line0) a m0 q ∨ InRegions (buildRs tb a m0) q ∨
      TabB q ∨ InRegions (gPowBlocks m0.dmem) q) : ∀ o ∈ poolObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q := by
  intro o ho hx
  have F := C.start
  obtain ⟨hs, hne, hnt⟩ := objs_ne o ho
  have hall : o.In proveImageAll := setupObj_in setup_sub_proveAll hs
  have hr := Obj.region (tb := tb) hall
  obtain ⟨h1, h3⟩ := F.image _ hr
  obtain ⟨hown, hlv⟩ := h3 q hx
  have hm := BarFix.mapped h1 hx
  rcases hq with hq | hq | ⟨r, hr', hq⟩ | hq | ⟨b, hb, hq⟩
  · exact F.imageOffFrame q ⟨_, hr, hx⟩ ⟨_, List.mem_singleton_self _, F.frame_of_rsp hq⟩
  · rcases hq with (hq | hq | ⟨i, -, hq⟩) | ⟨b, hb, hq⟩
    · exact hown hq
    · exact unm_none hq hm
    · exact hlv _ (line_live0 C.cold hq) hq
    · exact hlv b (F.arg_live (List.mem_append_left _ hb)) hq
  · rcases List.mem_append.1 hr' with hr' | hr'
    · rcases List.mem_append.1 hr' with hr' | hr'
      · rcases List.mem_append.1 hr' with hr' | hr'
        · rcases List.mem_append.1 hr' with hr' | hr'
          · exact C.reads q ⟨_, hr, hx⟩ ⟨r, hr', hq⟩
          · obtain rfl := List.mem_singleton.1 hr'
            exact obj_disjoint F.link hall (setupObj_in setup_sub_proveAll inTask_obj) hne hx hq
        · exact hlv r (F.arg_live (List.mem_append_left _ hr')) hq
      · exact hlv r (F.arg_live (List.mem_append_right _ hr')) hq
    · refine obj_fixed F.link hall (r := r) ?_ hq hx
      rcases List.mem_append.1 hr' with hr' | hr'
      · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_left _ hr'))).1
      · rcases List.mem_append.1 hr' with hr' | hr'
        · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_left _ hr'))).1
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
          · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_right _ hr'))).1
  · have ht : (Obj.static (gPowTablesLabel, 56)).In proveImageAll := warmStatics_prove _ (by simp [warmStatics])
    exact obj_disjoint F.link hall ht hnt hx hq
  · exact hlv b (gPow_live F.tables hb) hq

/-- **A window's byte** of a fill's arguments is one of the witness's windows. -/
theorem region_win {cold : Option Nat} {T : Nat} {cell : BitVec 64} {sc : Scratches} {fr : List (BitVec 64 × Nat)}
    {A : BuildArgs} (H : SG cold Q rt S σ0 T pool wp cell sc A cd tb m0 t fr wins bP l ba σ g d)
    (hq : InRegions (fa4 A (winsB A wins) t m0 g d.dmem).regions q) : ∃ i, WinQ ba (tableWin (winsB A wins) t i) q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 (show y ∈ winsOf d.dmem (g 173) (winsB A wins) t from hy)
  have hin : InRange (winAddr d.dmem (g 173) t c) (8 * (tableWin (winsB A wins) t c).len) q := hin
  have hl : (tableWin (winsB A wins) t c).len ≠ 0 := fun h0 ↦ by
    rw [h0] at hin
    exact absurd hin (Nat.not_lt_zero _)
  rw [winAddr_eq H.bufs.wins hl] at hin
  exact ⟨c, hin⟩

section
variable (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hSf : Sf + 8 ≤ S) (ht : t < 6)
  (H : SG (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb
    m0 t (freed1 a) wins bP l ba σ g d)
  (G : FillRegs tb (onFoot a m0) m0 (winsB (onFoot a m0) wins) t g d)
include C hSf ht H G

/-- **The call of table `t`'s fill in a process with no pool.** -/
theorem ColdIn.fill (R : RowS σ0 1 (coldScratch tb off line0) m0 t (freed1 a) l ba bP σ g d) :
    ColdFill (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0)
      (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d) n := by
  have F := C.start
  have h := F.buildPre
  have hS8 := F.eight
  have hi : ImageOffFrame S tb m0 := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, img_all hr, hq⟩ hx
  have hgb := gb_same h hS8 H.past
  refine ⟨rfl, C.lt, rfl, C.link, C.cold.pastL C.link hi hS8 h H.past, fun q hq hx ↦ ?_, fun q hq hx ↦ ?_,
    fun q hq ↦ ?_⟩
  · exact (image_off_frame hi hS8 h.rtPre.1.1 hx).1 (Fragment.callee_scratchRet h.rtPre.1 hSf G.rsp hq)
  · obtain ⟨r, hr, hin⟩ := hq
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hw⟩ := region_win H ⟨r, hr, hin⟩
      obtain ⟨x, hx', hin'⟩ := H.win hw
      obtain ⟨r', hr', hq'⟩ := hx
      obtain ⟨h1, h3⟩ := F.image _ (img_all hr')
      exact (H.byte (blocks_mem (g := g) hx') hin').2.1.elim (h3 q hq').1 fun hu ↦ unm_none hu (BarFix.mapped h1 hq')
    · obtain rfl := List.mem_singleton.1 hr
      have hin : InRange (ProverAsm.Statement.Commit.off (reg d .rsi) 96) 8 q := hin
      rw [G.rsi] at hin
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      rw [ProverAsm.Statement.Commit.off, add_ofNat_add] at hx
      obtain ⟨r', hr', hq'⟩ := hx
      exact F.imageOffFrame _ ⟨r', img_all hr', hq'⟩ ⟨_, List.mem_singleton_self _, F.frame_of_rsp
        (ctx_frame h (i := 96 + j) (by omega))⟩
  · refine C.not_obj ?_
    rcases hq with hq | ⟨r, hr, hq⟩ | hq | hq | ⟨v, hv, hq⟩ | hq
    · exact (reads_cls h hS8 ht H R hq).src.imp_right (·.imp_right .inl)
    · exact .inr (.inr (.inl ⟨r, List.mem_append_right _ (rodata_mem hr), hq⟩))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (by rw [← hgb]; exact hq))))
    · exact .inr (.inr (.inl ⟨_, List.mem_append_right _ (fillVt_mem hv), vt_in hq⟩))
    · exact .inr (.inr (.inl ⟨_, List.mem_append_right _ tls_mem, hq⟩))

/-- **The state at the setup's call, inside table `t`'s fill**, is a state of the build before the setup. The steps'
lanes and the start's line may be gone. -/
theorem ColdIn.before (M : PoolMade (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d) n Si Pl σ1 σ' p wp m me) :
    BeforeSetup rt S σ0 tb off (lineBlock line0 :: freed1 a) (l 0) m0 σ1 m := by
  have h := C.start.buildPre
  have N := M.now
  have P1 := later_past (d2 := m) (l2 := l)
    (W := InRegions (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0)
      (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).ws)
    h hSf H.past G.rsp N.rt N.ready N.own N.threads N.kept (fun _ _ ↦ rfl) N.live N.hole N.since
    (fun q hq ↦ N.out q fun hx ↦ hq (by
      rcases hx with hx | hx | hx | hx
      · exact .inl (.inl hx)
      · exact absurd hx.1 (show ¬ 2 ≤ 1 by decide)
      · rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact .inl (.inr (.inl hx))
        · exact .inl (.inr (.inr (.inl hx)))
        · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
      · exact .inr hx)) fun q hq ↦ by
        have hw : WsB tb m0 ba (winsB (onFoot a m0) wins) t q := by
          refine ws_cls ht H.bufs.wins (d := d) (g := g) ?_
          rw [← G.rsi]
          exact hq
        rcases hw with ⟨i, -, hw⟩ | hw | hw
        · obtain ⟨x, hx, hin⟩ := H.win hw
          exact .inl (looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1)
        · obtain ⟨j, hj, rfl⟩ := inRange_eq hw
          rw [ProverAsm.Statement.Commit.off, add_ofNat_add]
          exact .inr (.inl (h.frame.inFrag_iff.2 (by
            have := (frame_iff h).1 (ctx_frame h (i := 96 + j) (by omega)); omega)))
        · exact .inr (.inr hw)
  exact .of_pastL C.cold M.cold h P1 (fun _ hq ↦ hq) fun _ _ ↦ rfl

end

end

#guard_axioms ColdIn.fill
#guard_axioms ColdIn.before

end ProverAsm.Layout.X64.Build.S4
