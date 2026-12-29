module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF.Walks
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump`, `f`'s `g_log_below` (x86-64): the copy's contract

`spec`: `jumpF`'s `GLog.Spec`, the key `x` at `32(%rsp)`, the bound `MAX_CELLS`, the logarithm
stored at `124(%rsp)`, as an instance of the copies' common proof:

- the shared index (`index_entry`, from `entry_leaves`, `tag_leaves`, `slot_leaves`; R10 the
  segment kept for the cache's test): found, the logarithm stored, at the join or the miss
  (`hit_end`, `gLogBelow_lookup`);
- else the cache (`cache_entry`, from `cache_leaves`, `cache_walks`): found, the same
  (`gLogBelow_cache`);
- else `GPow::find` and the insert (`find_tail`, from `find_leaves` and `ins_leaves`; the key read
  back from the frame, which the calls keep).

`Inv` is the walks' invariant from the cache on: memory, RSP, RAX and the direction flag as at the
entry (`GI`), the copy's registers kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open LeanVM.Parameters (K)

@[expose] public section

/-- The walks' invariant: the machine as at the entry (`GI`), the copy's registers kept. -/
def Inv [Kraken.Labels] (z : HCtx) (m : MachineData) : Prop :=
  GI z m ∧ ∀ r ∈ kept, reg m r = reg z.m0 r

end

public section

variable [Kraken.Labels] {z : HCtx}

omit [Kraken.Labels] in
theorem kept_saved : ∀ r ∈ kept, calleeSaved r = true := by decide

/-- **A quiet leaf keeps `Inv`.** -/
theorem keeps_of {S : SState} (hq : Quiet S kept) (hax : S.reg .rax = some (.ptr 2 0)) :
    Keeps z (Inv z) S := fun _ _ _ _ P hwf hm ↦
  ⟨P.1.quiet hwf hm hq.1 hq.2.1 hax, fun r hr ↦ (hm.regs r _ (hq.2.2 r hr)).trans (P.2 r hr)⟩

end

public section

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx}

/-- **`jumpF`'s contract**: from the entry (6860), the key `x` at `32(%rsp)`,
`g_log_below(x, MAX_CELLS)`'s logarithm stored at `124(%rsp)` at the join (9534), its miss at the
miss (10111), or a stop entry in `GPow::find` or the insert. -/
theorem spec (hpl : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hFd : FindE E z.rt z.S) (hC : CacheInsertE E z.rt z.S)
    (hcs : CacheSound z.s) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {x : K}
    (hx : jumpF.key.Key z z.m0 x) : Spec E k jumpF z x 268435456 := by
  have hx' : WordAt z.m0.dmem (z.R + BitVec.ofNat 64 32) 8 x.lane.toNat := hx
  have hkey : ∀ (m : MachineData) (ex : List Region) (ret : BitVec 64), m.dmem = z.m0.dmem →
      key.eval (genv z m ex ret) = x.lane.toBitVec := fun m ex ret hd ↦
    (frame_load (o := 32) (by rw [hd]; exact hx')).trans (ofNat_lane x)
  have hb : (268435456 : Nat) ≤ ProverAsm.Model.Hints.maxIndex := by
    unfold ProverAsm.Model.Hints.maxIndex; decide
  have hfit : LocFit jumpF.dst := ⟨by decide, by decide, by decide⟩
  -- The entry's walk.
  set env := genv z z.m0 [] 0 with henv
  have hwf : env.WFRo := genv_wf H (fun _ h ↦ h) (by simp) (by simp)
  have hm : Match env (sNone []) z.m0 := genv_match H.rsp hw0 (by simp) (by simp)
  obtain ⟨hwE, ⟨e1mem, e1rsp, e1keep⟩, e1ax, e1cx, e1dx, e1si, e1di, e1r8, e1r10⟩ := entry_leaves
  have hk0 : ∀ {m : MachineData}, RegsAt wE.S1 env (.r10 :: kept) m →
      ∀ r ∈ kept, reg m r = reg z.m0 r := fun h r hr ↦
    h r (List.mem_cons_of_mem _ hr) _ (e1keep r hr)
  obtain ⟨hwT, hT0, hT0ax, hT2, hT2ax, hT2dx⟩ := tag_leaves
  obtain ⟨hwL, hL0, hL0ax, ⟨l1w, l1rsp, l1keep, l1res⟩, hL3, hL3ax, hL3di⟩ := slot_leaves
  refine index_entry (ks := .r10 :: kept)
    (fs := [⟨[(ltC (.load 3 8 4), true), (keyAt 3 key, true), (emptyAt 3, false)], wL.S1, .at 9534⟩,
      ⟨[(ltC (.load 3 8 4), false), (keyAt 3 key, true), (emptyAt 3, false)], wL.S1, .at 10111⟩])
    hpl hR hI H hw0 (by simp) hwf hm (kE := key) (hkey _ _ _ rfl) hwE
    ⟨e1mem, e1rsp, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ hwT hwL (fun lf hlf ↦ ?_) ⟨hT0, hT0ax⟩
    ⟨hT2, hT2ax, hT2dx⟩ ⟨hL0, hL0ax⟩ ⟨hL3, hL3ax, hL3di⟩ (fun m ex' ret hd _ ↦ hkey m ex' ret hd)
    (fun lf hlf m ex st' e Pm hk hwfm ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_)
    (fun st' hpc' P' hk hf ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  · -- In the shared index.
    have hg := gLogBelow_lookup (b := 268435456) (s := z.s) (x := x) (by rw [lookup_eq]; exact hf)
    have hv : ResV jumpF.dst ((Sym.load 3 8 4).eval (genv z m ex 0)) e := by
      show ((genv z m ex 0).load 3 8 4).toNat % 2 ^ 32 = e
      rw [hexp, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      have hend := fun (hj : e < 268435456 → st'.pc = Host.addrOf (k + jumpF.join))
          (hm' : ¬ e < 268435456 → st'.pc = Host.addrOf (k + jumpF.miss)) ↦
        hit_end (E := E) (cp := jumpF) H hfit Pm (hk0 hk) hwfm hm3 l1w l1rsp l1keep l1res hv hj hm' hg
    · have hb' : (ltC (.load 3 8 4)).eval (genv z m ex 0) = true := hc.1
      rw [ltC_eval (x := .load 3 8 4) hexp he32] at hb'
      exact .done _ (hend (fun _ ↦ hpc3) fun h ↦ absurd (of_decide_eq_true hb') h)
    · have hb' : (ltC (.load 3 8 4)).eval (genv z m ex 0) = false := hc.1
      rw [ltC_eval (x := .load 3 8 4) hexp he32] at hb'
      exact .done _ (hend (fun h ↦ absurd h (of_decide_eq_false hb')) fun _ ↦ hpc3)
  -- Not in the index: the cache, R10 the segment.
  have hl : SharedGPowTable.lookup z.s.mem.g x = none := by rw [lookup_eq]; exact hf
  have P : Inv z st'.data := ⟨P', hk0 hk⟩
  have h10 : reg st'.data .r10 = z.sa :=
    (hk .r10 List.mem_cons_self _ e1r10).trans genv_seg
  have hmC : (genv z st'.data [] 0).WFRo ∧ Match (genv z st'.data [] 0) sC st'.data := by
    refine ⟨genv_wf H (fun p hp ↦ P'.1 ▸ hp) (by simp) (by simp),
      genv_match (regs := [(.rax, .ptr 2 0), (.r10, .ptr 1 0)]) P'.2.1 (by rw [P'.1]; exact hw0)
        (fun p hp ↦ ?_) (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact P'.2.2.1.trans genv_gpow.symm
    · exact h10.trans genv_seg.symm
  obtain ⟨hwC, q0, a0, q1, a1, c1cx, c1x0, c1dx, c1si, c1di⟩ := cache_leaves
  obtain ⟨W, hq, k0w, k0rsp, k0keep, k0res⟩ := cache_walks
  have kq : ∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S1, wK.S2, wK.S3], Keeps z (Inv z) S :=
    fun S hS ↦ keeps_of (hq S hS).1 (hq S hS).2
  refine cache_entry (I := Inv z) hpl hR hI H hw0 (fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2.1⟩) hwC
    (keeps_of q0 a0) (keeps_of q1 a1) ⟨c1cx, c1x0, c1dx, c1si, c1di⟩
    (fun P ↦ hkey _ _ _ P.1.1) W
    (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp))
    (kq _ (by simp)) (kq _ (by simp)) (fun m ex ret P ↦ hkey m ex ret P.1.1)
    (fun lf hlf m ex st'' e Pm hwfm hH hval he32 hce ↦ ?_) (fun st'' hpc'' P'' hce ↦ ?_) hpc' P
    hmC
  · -- In the cache.
    have hg := gLogBelow_cache (b := 268435456) hl hce
    have hv : ResV jumpF.dst ((Sym.load 3 8 4).eval (genv z m ex 0)) e := by
      show ((genv z m ex 0).load 3 8 4).toNat % 2 ^ 32 = e
      rw [hval, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      obtain ⟨hm', hc', hpc'⟩ := hH
      have hend := fun (hj : e < 268435456 → st''.pc = Host.addrOf (k + jumpF.join))
          (hm'' : ¬ e < 268435456 → st''.pc = Host.addrOf (k + jumpF.miss)) ↦
        hit_end (E := E) (cp := jumpF) H hfit Pm.1 Pm.2 hwfm hm' k0w k0rsp k0keep k0res hv hj hm'' hg
    · have hb' : (ltC (.load 3 8 4)).eval (genv z m ex 0) = true := hc'.1
      rw [ltC_eval (x := .load 3 8 4) hval he32] at hb'
      exact .done _ (hend (fun _ ↦ hpc') fun h ↦ absurd (of_decide_eq_true hb') h)
    · have hb' : (ltC (.load 3 8 4)).eval (genv z m ex 0) = false := hc'.1
      rw [ltC_eval (x := .load 3 8 4) hval he32] at hb'
      exact .done _ (hend (fun h ↦ absurd h (of_decide_eq_false hb')) fun _ ↦ hpc')
  -- Neither: `GPow::find` and the insert; the key read back from the frame.
  obtain ⟨hwF, hF0, hwR, hR0, hR1⟩ := find_leaves
  obtain ⟨hwI, hI0⟩ := ins_leaves
  have hkb : ∀ p, InRange (z.R + BitVec.ofNat 64 32) 8 p → ¬ jumpF.dst.Bytes z p :=
    fun _ hp ↦ frame_apart H (o1 := 32) (n1 := 8) (o2 := 124) (n2 := 4) (by decide) (by decide)
      (by decide) (by decide) (.inl (by decide)) hp
  refine find_tail (cp := jumpF) (ks := kept) (c := ltC (.load 0 132 4))
    (vR := .un .trunc .W32 (.reg .rdx)) hpl hR hF hI hFd hC hcs H hw0 hfit
    hb hl hce kept_saved (by decide)
    (fun _ hr ↦ hr) hwF hF0 hwR hR0 hR1 hwI (fun lf hlf ↦ ?_) hpc'' P''.1 P''.2
    (fun _ ↦ hkey _ _ _ P''.1.1) (fun _ ↦ rfl)
    (fun m ret _ hag ↦ (frame_load (o := 32) (frameWord_of_agree H (by decide) hkb hag hx')).trans
      (ofNat_lane x))
    (fun m _ _ ↦ by
      apply BitVec.eq_of_toNat_eq
      show ((UnOp.apply .trunc .W32 (reg m .rdx)).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, trunc32_toNat, Nat.mod_mod])
    (fun m _ _ e he ↦ by
      show (UnOp.apply .trunc .W32 (reg m .rdx)).toNat % 2 ^ 32 = e
      rw [trunc32_toNat, Nat.mod_mod, he])
    (fun _ _ _ _ _ hres he32 ↦ ltC_eval (x := .load 0 132 4) (Loc.Res.load (o := 124) hres) he32)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact ⟨hI0, .inl ⟨rfl, fun _ h ↦ h.1⟩⟩
  · exact ⟨hI0, .inr ⟨rfl, fun _ h ↦ h.1⟩⟩

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF
