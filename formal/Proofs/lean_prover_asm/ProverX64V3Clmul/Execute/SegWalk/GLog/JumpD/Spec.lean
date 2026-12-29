module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD.Walks
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump`, `d`'s `g_log_below` (x86-64): the copy's contract

`spec`: `jumpD`'s `GLog.Spec`, the key `x` at `160(%rsp)`, the bound `b` the program's length (its
word at the program's `16`, the program at `88(%rsp)`), the logarithm to EBP, as an instance of the
copies' common proof:

- the shared index (`index_entry`, from `entry_leaves`, `tag_leaves`, `slot_leaves`; RDX the key,
  R10 the segment, R13 the bound kept): found, the logarithm at the join or the miss (`hit_end`,
  `gLogBelow_lookup`);
- else the cache (`cache_entry`, from `cache_leaves`, `cache_walks`): found, the same
  (`gLogBelow_cache`);
- else `GPow::find` and the insert (`find_tail`, from `find_leaves` and `ins_leaves`).

`Inv` is the walks' invariant from the cache on: memory, RSP, RAX and the direction flag as at the
entry (`GI`), the copy's registers kept, R13 the bound, RDX the key.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open LeanVM.Parameters (K)

@[expose] public section

/-- The walks' invariant: the machine as at the entry (`GI`), the copy's registers kept, R13 the
bound `b`, RDX the key `x`. -/
def Inv [Kraken.Labels] (z : HCtx) (b : Nat) (x : K) (m : MachineData) : Prop :=
  GI z m ∧ (∀ r ∈ kept, reg m r = reg z.m0 r) ∧ reg m .r13 = BitVec.ofNat 64 b ∧
    reg m .rdx = x.lane.toBitVec

end

public section

theorem kept_saved : ∀ r ∈ Reg64.r13 :: kept, calleeSaved r = true := by decide

theorem bndC_core (b e : Nat) :
    (decide (b < e) || decide (b = e)) = !decide (e < b) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

variable [Kraken.Labels] {z : HCtx}

/-- `bndC`, R13 the bound `b`, of `e`. -/
theorem bndC_eval {env : Env} {y : Sym} {b e : Nat} (hr : (Sym.reg .r13).eval env = BitVec.ofNat 64 b)
    (hy : y.eval env = BitVec.ofNat 64 e) (hb : b < 2 ^ 64) (he : e < 2 ^ 64) :
    (bndC y).eval env = !decide (e < b) := by
  show (CmpOp.apply .ult .W64 ((Sym.reg .r13).eval env) (y.eval env) ||
    CmpOp.apply .eq .W64 ((Sym.reg .r13).eval env) (y.eval env)) = _
  rw [hr, hy, LoopEnv.ult64_apply, LoopEnv.eq64_apply, LoopEnv.toNat_ofNat64 hb,
    LoopEnv.toNat_ofNat64 he]
  exact bndC_core b e

/-- **A leaf keeping RDX, R13 and the copy's registers keeps `Inv`.** -/
theorem keeps_of {b : Nat} {x : K} {S : SState} (hq : Quiet S (.rdx :: .r13 :: kept))
    (hax : S.reg .rax = some (.ptr 2 0)) : Keeps z (Inv z b x) S := fun _ _ _ _ P hwf hm ↦
  ⟨P.1.quiet hwf hm hq.1 hq.2.1 hax,
    fun r hr ↦ (hm.regs r _ (hq.2.2 r (.tail _ (.tail _ hr)))).trans (P.2.1 r hr),
    (hm.regs .r13 _ (hq.2.2 .r13 (.tail _ (.head _)))).trans P.2.2.1,
    (hm.regs .rdx _ (hq.2.2 .rdx (.head _))).trans P.2.2.2⟩

end

public section

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx}

/-- **`jumpD`'s contract**: from the entry (5155), the key `x` at `160(%rsp)`, the program at
`88(%rsp)` and its length `b` (at most `MAX_INDEX`) at its `16`, which the run may read, `g_log_below(x, b)`'s logarithm in
EBP at the join (6860), its miss at the miss (10066), or a stop entry in `GPow::find` or the
insert. -/
theorem spec (hpl : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hFd : FindE E z.rt z.S) (hC : CacheInsertE E z.rt z.S)
    (hcs : CacheSound z.s) (hlen : Reads E (InRange (BitVec.ofNat 64 z.prog + 16#64) 8)) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {b : Nat}
    (hp : WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hb : WordAt z.m0.dmem (BitVec.ofNat 64 z.prog + 16#64) 8 b)
    (hnw : NoWrap (BitVec.ofNat 64 z.prog + 16#64) 8)
    (hap : ∀ r ∈ gRegs z, Apart (BitVec.ofNat 64 z.prog + 16#64) 8 r.1 r.2)
    (hbm : b ≤ ProverAsm.Model.Hints.maxIndex) {x : K} (hx : jumpD.key.Key z z.m0 x) :
    Spec E k jumpD z x b := by
  have hx' : WordAt z.m0.dmem (z.R + BitVec.ofNat 64 160) 8 x.lane.toNat := hx
  have hkey : ∀ (m : MachineData) (ex : List Region) (ret : BitVec 64), m.dmem = z.m0.dmem →
      key.eval (genv z m ex ret) = x.lane.toBitVec := fun m ex ret hd ↦
    (frame_load (o := 160) (by rw [hd]; exact hx')).trans (ofNat_lane x)
  have hb64 : b < 2 ^ 64 :=
    lt_of_le_of_lt hbm (by unfold ProverAsm.Model.Hints.maxIndex; decide)
  -- The entry's walk, region `3` the program's length.
  set q := BitVec.ofNat 64 z.prog + 16#64 with hq
  set env := genv z z.m0 [(q, 8)] 0 with henv
  have hwf : env.WFRo := genv_wf H (fun _ h ↦ h)
    (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact ⟨hb.1, hnw⟩)
    (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hap)
  have hb3 : env.base 3 = q := genv_base_ex (j := 0) (show [(q, 8)][0]? = some _ from rfl)
  have hm : Match env sE z.m0 := by
    refine genv_match H.rsp hw0 (by simp) (fun p hp' ↦ ?_)
    simp only [List.mem_singleton] at hp'
    subst hp'
    show (Sym.load 0 96 8).eval env = env.base 3 + BitVec.ofInt 64 (-16)
    rw [show (Sym.load 0 96 8).eval env = BitVec.ofNat 64 z.prog from frame_load (o := 88) hp,
      hb3, hq, BitVec.add_assoc, show 16#64 + BitVec.ofInt 64 (-16) = 0#64 by decide,
      BitVec.add_zero]
  have hbnd : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 b :=
    LoopEnv.load_of_wordAt hb3 (by
      rw [show env.mem0 = z.m0.dmem from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact hb)
  obtain ⟨hwE, ⟨e1mem, e1rsp, e1keep⟩, e1ax, e1cx, e1dx, e1si, e1di, e1r8, e1rdx, e1r10,
    e1r13⟩ := entry_leaves
  have ks0 : ∀ {m : MachineData}, RegsAt wE.S1 env (.rdx :: .r10 :: .r13 :: kept) m →
      (∀ r ∈ kept, reg m r = reg z.m0 r) ∧ reg m .r10 = z.sa ∧ reg m .r13 = BitVec.ofNat 64 b ∧
        reg m .rdx = x.lane.toBitVec := fun h ↦
    ⟨fun r hr ↦ h r (.tail _ (.tail _ (.tail _ hr))) _ (e1keep r hr),
      (h .r10 (.tail _ (.head _)) _ e1r10).trans genv_seg,
      (h .r13 (.tail _ (.tail _ (.head _))) _ e1r13).trans hbnd,
      (h .rdx (.head _) _ e1rdx).trans (hkey _ _ _ rfl)⟩
  obtain ⟨hwT, hT0, hT0ax, hT2, hT2ax, hT2r8⟩ := tag_leaves
  obtain ⟨hwL, hL0, hL0ax, ⟨l1mem, l1rsp, l1keep⟩, l1bp, hL3, hL3ax, hL3di⟩ := slot_leaves
  have hW0 : ∀ {S : SState}, S.mem = [] → writesWithin S jumpD.dst.lim = true := by
    intro S h
    show S.mem.all _ = true
    rw [h]; rfl
  refine index_entry (ks := .rdx :: .r10 :: .r13 :: kept)
    (fs := [⟨[(bndC (.load 3 8 4), true), (keyAt 3 (.reg .rdx), true), (emptyAt 3, false)], wL.S1,
        .at 10066⟩,
      ⟨[(bndC (.load 3 8 4), false), (keyAt 3 (.reg .rdx), true), (emptyAt 3, false)], wL.S1,
        .at 6860⟩])
    hpl hR hI H hw0 (fun e he i hi ↦ by
      obtain rfl := List.mem_singleton.1 he
      exact hlen _ _ (ProverAsm.Runtime.inRange_at _ hi)) hwf hm (kE := key) (hkey _ _ _ rfl) hwE
    ⟨e1mem, e1rsp, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ hwT hwL (fun lf hlf ↦ ?_) ⟨hT0, hT0ax⟩
    ⟨hT2, hT2ax, hT2r8⟩ ⟨hL0, hL0ax⟩ ⟨hL3, hL3ax, hL3di⟩ (fun m _ _ _ hk ↦ (ks0 hk).2.2.2)
    (fun lf hlf m ex st' e Pm hk hwfm ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_)
    (fun st' hpc' P' hk hf ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  · -- In the shared index.
    have hg := gLogBelow_lookup (b := b) (s := z.s) (x := x) (by rw [lookup_eq]; exact hf)
    have hbv : (bndC (.load 3 8 4)).eval (genv z m ex 0) = !decide (e < b) :=
      bndC_eval (ks0 hk).2.2.1 hexp hb64 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      have hend := fun (hj : e < b → st'.pc = Host.addrOf (k + jumpD.join))
          (hm' : ¬ e < b → st'.pc = Host.addrOf (k + jumpD.miss)) ↦
        hit_end (E := E) (cp := jumpD) H trivial Pm (ks0 hk).1 hwfm hm3 (hW0 l1mem) l1rsp l1keep l1bp hexp
          hj hm' hg
    · have hb' : (bndC (.load 3 8 4)).eval (genv z m ex 0) = true := hc.1
      rw [hbv] at hb'
      exact .done _ (hend (fun h ↦ absurd h (by simpa using hb')) fun _ ↦ hpc3)
    · have hb' : (bndC (.load 3 8 4)).eval (genv z m ex 0) = false := hc.1
      rw [hbv] at hb'
      exact .done _ (hend (fun _ ↦ hpc3) fun h ↦ absurd (by simpa using hb') h)
  -- Not in the index: the cache, R10 the segment.
  have hl : SharedGPowTable.lookup z.s.mem.g x = none := by rw [lookup_eq]; exact hf
  obtain ⟨k1, h10, h13, hdx⟩ := ks0 hk
  have P : Inv z b x st'.data := ⟨P', k1, h13, hdx⟩
  have hmC : (genv z st'.data [] 0).WFRo ∧ Match (genv z st'.data [] 0) sC st'.data := by
    refine ⟨genv_wf H (fun p hp ↦ P'.1 ▸ hp) (by simp) (by simp),
      genv_match (regs := [(.rax, .ptr 2 0), (.r10, .ptr 1 0)]) P'.2.1 (by rw [P'.1]; exact hw0)
        (fun p hp ↦ ?_) (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact P'.2.2.1.trans genv_gpow.symm
    · exact h10.trans genv_seg.symm
  obtain ⟨hwC, q0, a0, q1, a1, c1cx, c1x0, c1dx, c1si, c1di⟩ := cache_leaves
  obtain ⟨W, hqG, hqK, ⟨k0mem, k0rsp, k0keep⟩, k0bp⟩ := cache_walks
  have kG : ∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0], Keeps z (Inv z b x) S :=
    fun S hS ↦ keeps_of (hqG S hS).1 (hqG S hS).2
  have kK : ∀ S ∈ [wK.S1, wK.S2, wK.S3], Keeps z (Inv z b x) S := fun S hS _ _ _ _ P hwf hm ↦
    have hq := (hqK S hS).1
    ⟨P.1.quiet hwf hm hq.1 hq.2.1 (hqK S hS).2.1,
      fun r hr ↦ (hm.regs r _ (hq.2.2 r (.tail _ hr))).trans (P.2.1 r hr),
      (hm.regs .r13 _ (hq.2.2 .r13 (.head _))).trans P.2.2.1,
      (hm.regs .rdx _ (hqK S hS).2.2).trans (hkey _ _ _ P.1.1)⟩
  refine cache_entry (I := Inv z b x) hpl hR hI H hw0 (fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2.1⟩) hwC
    (keeps_of q0 a0) (keeps_of q1 a1) ⟨c1cx, c1x0, c1dx, c1si, c1di⟩ (fun P ↦ P.2.2.2) W
    (kG _ (by simp)) (kG _ (by simp)) (kG _ (by simp)) (kG _ (by simp)) (kK _ (by simp))
    (kK _ (by simp)) (kK _ (by simp)) (fun _ _ _ P ↦ P.2.2.2)
    (fun lf hlf m ex st'' e Pm hwfm hH hval he32 hce ↦ ?_) (fun st'' hpc'' P'' hce ↦ ?_) hpc' P
    hmC
  · -- In the cache.
    have hg := gLogBelow_cache (b := b) hl hce
    have hbv : (bndC (.load 3 8 4)).eval (genv z m ex 0) = !decide (e < b) :=
      bndC_eval Pm.2.2.1 hval hb64 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    all_goals
      obtain ⟨hm', hc', hpc'⟩ := hH
      have hend := fun (hj : e < b → st''.pc = Host.addrOf (k + jumpD.join))
          (hm'' : ¬ e < b → st''.pc = Host.addrOf (k + jumpD.miss)) ↦
        hit_end (E := E) (cp := jumpD) H trivial Pm.1 Pm.2.1 hwfm hm' (hW0 k0mem) k0rsp k0keep k0bp hval hj
          hm'' hg
    · have hb' : (bndC (.load 3 8 4)).eval (genv z m ex 0) = true := hc'.1
      rw [hbv] at hb'
      exact .done _ (hend (fun h ↦ absurd h (by simpa using hb')) fun _ ↦ hpc')
    · have hb' : (bndC (.load 3 8 4)).eval (genv z m ex 0) = false := hc'.1
      rw [hbv] at hb'
      exact .done _ (hend (fun _ ↦ hpc') fun h ↦ absurd (by simpa using hb') h)
  -- Neither: `GPow::find` and the insert.
  obtain ⟨hwF, hF0, hwR, hR0, hR1⟩ := find_leaves
  obtain ⟨hwI, hI0⟩ := ins_leaves
  refine find_tail (cp := jumpD) (ks := .r13 :: kept)
    (c := (bndC (.un .trunc .W32 (.reg .rbp))).not) (vR := .un .trunc .W32 (.reg .rdx)) hpl hR hF hI hFd hC hcs H hw0 trivial
    hbm hl hce kept_saved (by decide) (fun _ hr ↦ .tail _ hr) hwF hF0 hwR hR0 hR1
    hwI (fun lf hlf ↦ ?_) hpc'' P''.1 P''.2.1 (fun _ ↦ P''.2.2.2) (fun _ ↦ P''.2.2.1)
    (fun m ret _ hag ↦ (frame_load (o := 160)
      (frameWord_of_agree (l := jumpD.dst) H (by decide) (fun _ _ h ↦ h) hag hx')).trans
      (ofNat_lane x))
    (fun _ _ _ ↦ rfl)
    (fun m _ _ e he ↦ by
      show UnOp.apply .trunc .W32 (reg m .rdx) = BitVec.ofNat 64 e
      rw [LoopEnv.trunc32_eval, he])
    (fun m ex ret e hk hres he32 ↦ by
      show (!(bndC (.un .trunc .W32 (.reg .rbp))).eval (genv z m ex ret)) = _
      rw [bndC_eval (env := genv z m ex ret) ((hk .r13 (.head _)).trans P''.2.2.1) (by
          show UnOp.apply .trunc .W32 (reg m .rbp) = _
          rw [LoopEnv.trunc32_eval, show reg m .rbp = BitVec.ofNat 64 e from hres,
            LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he32]) hb64 (by omega),
        Bool.not_not])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact ⟨hI0, .inr ⟨rfl, fun _ h ↦ by
      show (!(bndC (.un .trunc .W32 (.reg .rbp))).eval _) = false
      rw [h.1]; rfl⟩⟩
  · exact ⟨hI0, .inl ⟨rfl, fun _ h ↦ by
      show (!(bndC (.un .trunc .W32 (.reg .rbp))).eval _) = true
      rw [h.1]; rfl⟩⟩

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD
