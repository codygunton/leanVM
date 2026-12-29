module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA.Walks
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref`, `a2`'s first `g_log_below` (x86-64): the copy's contract

`spec`: `derefA`'s `GLog.Spec`, the key `x` in RBX, the segment in RDI, the bound `MAX_CELLS`, as
an instance of the copies' common proof:

- the shared index (`index_entry`, from `entry_leaves`, `tag_leaves`, `slot_leaves`): found, the
  logarithm (R12) at the join or the miss (`hit_end`, `gLogBelow_lookup`);
- else the cache (`cache_entry`, from `cache_leaves`, `cache_walks`): found, the same
  (`gLogBelow_cache`);
- else `GPow::find` and the insert (`find_tail`, from `find_leaves` and `ins_leaves`).

`Inv` is the walks' invariant from the cache on: memory, RSP, RAX and the direction flag as at the
entry (`GI`), the copy's registers kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA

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

/-- **`derefA`'s contract**: from the entry (5456), the key `x` in RBX and the segment in RDI,
`g_log_below(x, MAX_CELLS)`'s logarithm in R12 at the join (6305), its miss at the miss (6312), or
a stop entry in `GPow::find` or the insert. -/
theorem spec (hpl : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hFd : FindE E z.rt z.S) (hC : CacheInsertE E z.rt z.S)
    (hcs : CacheSound z.s) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    (hdi : reg z.m0 .rdi = z.sa) {x : K} (hx : derefA.key.Key z z.m0 x) :
    Spec E k derefA z x 268435456 := by
  have hx' : reg z.m0 .rbx = x.lane.toBitVec := hx
  have hkey : ∀ {m : MachineData} {ex : List Region} {ret : BitVec 64}, Inv z m →
      (Sym.reg .rbx).eval (genv z m ex ret) = x.lane.toBitVec := fun P ↦
    (P.2 .rbx (by simp [kept])).trans hx'
  have hb : (268435456 : Nat) ≤ ProverAsm.Model.Hints.maxIndex := by
    unfold ProverAsm.Model.Hints.maxIndex; decide
  -- The entry's walk.
  set env := genv z z.m0 [] 0 with henv
  have hwf : env.WFRo := genv_wf H (fun _ h ↦ h) (by simp) (by simp)
  have hm : Match env (sNone [(.rdi, .ptr 1 0)]) z.m0 := by
    refine genv_match H.rsp hw0 (fun p hp ↦ ?_) (by simp)
    simp only [List.mem_singleton] at hp
    subst hp
    rw [show (Sym.ptr 1 0).eval env = z.sa + BitVec.ofNat 64 0 from
      LoopEnv.env_ptr (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl) 0]
    exact hdi.trans (BitVec.add_zero _).symm
  obtain ⟨hwE, ⟨e1mem, e1rsp, e1keep⟩, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ := entry_leaves
  have hk0 : ∀ {m : MachineData}, RegsAt wE.S1 env (.r12 :: kept) m →
      ∀ r ∈ kept, reg m r = reg z.m0 r := fun h r hr ↦
    h r (List.mem_cons_of_mem _ hr) _ (e1keep r (List.mem_cons_of_mem _ hr))
  obtain ⟨hwT, hT0, hT0ax, hT2, hT2ax, hT2dx⟩ := tag_leaves
  obtain ⟨hwL, hL0, hL0ax, ⟨l1mem, l1rsp, l1keep⟩, -, l1r12, hL3, hL3ax, hL3di⟩ := slot_leaves
  refine index_entry (ks := .r12 :: kept)
    (fs := [⟨[(bigE, true), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6312⟩,
      ⟨[(bigE, false), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6305⟩])
    hpl hR hI H hw0 (fun _ h ↦ absurd h List.not_mem_nil) hwf hm (kE := .reg .rbx) hx' hwE ⟨e1mem, e1rsp, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ hwT hwL
    (fun lf hlf ↦ ?_) ⟨hT0, hT0ax⟩ ⟨hT2, hT2ax, hT2dx⟩ ⟨hL0, hL0ax⟩ ⟨hL3, hL3ax, hL3di⟩
    (fun m _ _ _ hk ↦ (hk0 hk .rbx (by simp [kept])).trans hx')
    (fun lf hlf m ex st' e Pm hk hwfm ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_)
    (fun st' hpc' P' hk hf ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  · -- In the shared index.
    have hg := gLogBelow_lookup (b := 268435456) (s := z.s) (x := x) (by rw [lookup_eq]; exact hf)
    have hbig : bigE.eval (genv z m ex 0) = !decide (e < 268435456) := by
      show (!CmpOp.apply .ult .W32 ((genv z m ex 0).load 3 8 4) (BitVec.ofNat 64 268435456)) = _
      rw [hexp, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
      rfl
    have hW : writesWithin wL.S1 derefA.dst.lim = true := by
      show wL.S1.mem.all _ = true
      rw [l1mem]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      have hend := fun (hj : e < 268435456 → st'.pc = Host.addrOf (k + derefA.join))
          (hm' : ¬ e < 268435456 → st'.pc = Host.addrOf (k + derefA.miss)) ↦
        hit_end (E := E) (cp := derefA) H trivial Pm (hk0 hk) hwfm hm3 hW l1rsp l1keep l1r12 hexp hj hm' hg
    · have hb' : bigE.eval (genv z m ex 0) = true := hc.1
      rw [hbig] at hb'
      exact .done _ (hend (fun h ↦ absurd h (by simpa using hb')) fun _ ↦ hpc3)
    · have hb' : bigE.eval (genv z m ex 0) = false := hc.1
      rw [hbig] at hb'
      exact .done _ (hend (fun _ ↦ hpc3) fun h ↦ absurd (by simpa using hb') h)
  -- Not in the index: the cache.
  have hl : SharedGPowTable.lookup z.s.mem.g x = none := by rw [lookup_eq]; exact hf
  have P : Inv z st'.data := ⟨P', hk0 hk⟩
  obtain ⟨hwC, q0, a0, q1, a1, c1cx, c1x0, c1dx, c1si, c1di⟩ := cache_leaves
  obtain ⟨W, hq, hr12⟩ := cache_walks
  have kq : ∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S0, wK.S1, wK.S2, wK.S3], Keeps z (Inv z) S :=
    fun S hS ↦ keeps_of (hq S hS).1 (hq S hS).2
  have kc : ∀ {S : SState}, Quiet S (.r12 :: kept) → S.reg .rax = some (.ptr 2 0) →
      Keeps z (Inv z) S := fun q a ↦
    keeps_of ⟨q.1, q.2.1, fun r hr ↦ q.2.2 r (List.mem_cons_of_mem _ hr)⟩ a
  refine cache_entry (I := Inv z) hpl hR hI H hw0 (fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2.1⟩)
    hwC
    (kc q0 a0) (kc q1 a1) ⟨c1cx, c1x0, c1dx, c1si, c1di⟩ hkey W
    (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp)) (kq _ (by simp))
    (kq _ (by simp)) (kq _ (by simp)) (fun _ _ _ P ↦ hkey P)
    (fun lf hlf m ex st'' e Pm hwfm hH hval he32 hce ↦ ?_) (fun st'' hpc'' P'' hce ↦ ?_) hpc' P
    (genv_none H P.1.1 P.1.2.1 (by rw [P.1.1]; exact hw0) P.1.2.2.1 0)
  · -- In the cache.
    have hg := gLogBelow_cache (b := 268435456) hl hce
    have hsm : smallE.eval (genv z m ex 0) = decide (e < 268435456) := by
      show CmpOp.apply .ult .W32 ((genv z m ex 0).load 3 8 4) (BitVec.ofNat 64 268435456) = _
      rw [hval, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
      rfl
    have hW : writesWithin wK.S0 derefA.dst.lim = true := by
      show wK.S0.mem.all _ = true
      rw [(hq wK.S0 (by simp)).1.1]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      obtain ⟨hm', hc', hpc'⟩ := hH
      have hend := fun (hj : e < 268435456 → st''.pc = Host.addrOf (k + derefA.join))
          (hm'' : ¬ e < 268435456 → st''.pc = Host.addrOf (k + derefA.miss)) ↦
        hit_end (E := E) (cp := derefA) H trivial Pm.1 Pm.2 hwfm hm' hW (hq wK.S0 (by simp)).1.2.1
          (hq wK.S0 (by simp)).1.2.2 hr12 hval hj hm'' hg
    · have hb' : smallE.eval (genv z m ex 0) = true := hc'.1
      rw [hsm] at hb'
      exact .done _ (hend (fun _ ↦ hpc') fun h ↦ absurd (of_decide_eq_true hb') h)
    · have hb' : smallE.eval (genv z m ex 0) = false := hc'.1
      rw [hsm] at hb'
      exact .done _ (hend (fun h ↦ absurd h (of_decide_eq_false hb')) fun _ ↦ hpc')
  -- Neither: `GPow::find` and the insert.
  obtain ⟨hwF, hF0, hwR, hR0, hR1⟩ := find_leaves
  obtain ⟨hwI, hI0⟩ := ins_leaves
  refine find_tail (cp := derefA) (ks := kept) (c := smallR)
    (vR := .un .trunc .W32 (.reg .rdx)) hpl hR hF hI hFd hC hcs H hw0 trivial hb hl hce kept_saved
    (by decide) (fun _ hr ↦ hr) hwF hF0 hwR hR0 hR1 hwI (fun lf hlf ↦ ?_) hpc'' P''.1 P''.2
    (fun _ ↦ hkey P'') (fun _ ↦ rfl)
    (fun m _ hk _ ↦ (hk .rbx (by simp [kept])).trans ((P''.2 .rbx (by simp [kept])).trans hx'))
    (fun _ _ _ ↦ rfl)
    (fun m _ _ e he ↦ by
      show UnOp.apply .trunc .W32 (reg m .rdx) = BitVec.ofNat 64 e
      rw [LoopEnv.trunc32_eval, he])
    (fun m _ _ e _ hres he32 ↦ by
      show CmpOp.apply .ult .W32 (reg m .r12) (BitVec.ofNat 64 268435456) = _
      rw [show reg m .r12 = BitVec.ofNat 64 e from hres, LoopEnv.ult32_apply,
        LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]
      rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact ⟨hI0, .inl ⟨rfl, fun _ h ↦ h.1⟩⟩
  · exact ⟨hI0, .inr ⟨rfl, fun _ h ↦ h.1⟩⟩

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA
