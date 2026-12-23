module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Probe
public import ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA.Walks

/-!
# `walk::<Segment>`'s `Deref`, `a2`'s first `g_log_below` (x86-64): the shared index

`index`: from the copy's entry (5456, the key `x` in RBX, the segment in RDI), the home slot of
`x` past its bounds check (`entry_leaves`), then the probe (`idx_probe`, `tag_leaves`,
`slot_leaves`): `x` in the index with exponent `e` at the join (6305, `e` below `MAX_CELLS`) or the
miss (6312), R12 `e`; else not in it, at the cache's test (5491).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Hints.FindProof (Co kOf)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf)
open LeanVM.Parameters (K)

public section

variable [Host] {k : Nat} {z : HCtx}

omit [Host] in
/-- A key's lane, as the probe's `kOf` reads it. -/
theorem kOf_lane (x : K) : kOf x.lane.toBitVec = x := by
  cases x; rfl

/-- **The shared index**, from the entry (5456) with the key `x` in RBX and the segment in RDI:
`x` found with exponent `e` (R12) at the join (6305) below `MAX_CELLS` or else the miss (6312), or
not found at the cache's test (5491); the machine as at the entry (`GI`), the kept registers kept
(and R12 where not found). -/
theorem index (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    (hdf : z.m0.df = false) (hdi : reg z.m0 .rdi = z.sa) {x : K}
    (hx : reg z.m0 .rbx = x.lane.toBitVec) {R : MachineState → Prop}
    (found : ∀ (st : MachineState) (e : Nat),
      (st.pc = Host.addrOf (k + 6305) ∧ e < 268435456 ∨
        st.pc = Host.addrOf (k + 6312) ∧ 268435456 ≤ e) →
      GI z st.data → (∀ r ∈ kept, reg st.data r = reg z.m0 r) →
      reg st.data .r12 = BitVec.ofNat 64 e → z.s.mem.g.index.find x = some e →
      Eventually (step1 Host.exe) R st)
    (miss : ∀ st : MachineState, st.pc = Host.addrOf (k + 5491) → GI z st.data →
      (∀ r ∈ Reg64.r12 :: kept, reg st.data r = reg z.m0 r) → z.s.mem.g.index.find x = none →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨z.m0, Host.addrOf (k + 5456)⟩ := by
  have hco := H.on.held.co
  set co := idxOf z.gh z.s.mem.g with hcoDef
  set env := genv z z.m0 [] 0 with henv
  have hr0 : rspOf z.m0 = z.R := H.rsp
  have hwf : env.WFRo := genv_wf H (fun _ h ↦ h) (by simp) (by simp)
  have hm : Match env (sNone [(.rdi, .ptr 1 0)]) z.m0 := by
    refine genv_match hr0 hw0 (fun p hp ↦ ?_) (by simp)
    simp only [List.mem_singleton] at hp
    subst hp
    rw [show (Sym.ptr 1 0).eval env = z.sa + BitVec.ofNat 64 0 from
      LoopEnv.env_ptr (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl) 0]
    exact hdi.trans (BitVec.add_zero _).symm
  obtain ⟨h32, hn, h56, hn'⟩ := genv_idx (ex := []) (ret := 0) H.on.held.idx
  obtain ⟨hwE, ⟨e1mem, e1rsp, e1keep⟩, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ := entry_leaves
  have hy : (Sym.reg .rbx).eval env = x.lane.toBitVec := hx
  refine walk_then hpl hwE hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- The home slot past the tags: excluded.
    have hc' : (boundAt 2 40 64 (.reg .rbx)).eval env = true := hc
    rw [boundAt_false hco hn hn'] at hc'
    cases hc'
  have P1 : GI z st1.data :=
    ⟨(hm1.dmem_eq_ro hwf e1mem), (hm1.regs .rsp _ e1rsp).trans genv_rsp,
      (hm1.regs .rax _ e1ax).trans genv_gpow, hm1.df.trans hdf⟩
  have k1 : ∀ r ∈ Reg64.r12 :: kept, reg st1.data r = reg z.m0 r :=
    fun r hr ↦ hm1.regs r _ (e1keep r hr)
  obtain ⟨hwT, hT0, hT0ax, hT2, hT2ax, hT2dx⟩ := tag_leaves
  obtain ⟨hwL, hL0, hL0ax, ⟨l1mem, l1rsp, l1keep⟩, l1ax, l1r12, hL3, hL3ax, hL3di⟩ := slot_leaves
  have hmask : (maskAt 2 40).eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [maskAt_eval (e := co.e) (hn.trans (by rw [← hco.pow]; rfl)), ← hco.pow]
  refine idx_probe (I := GI z) (tR := .r8) (iR := .rdi) (sR := .rsi) (nR := .rdx) (mR := .rcx)
    (pR := .rdx) (kS := .reg .rbx) (ks := .r12 :: kept)
    (fs := [⟨[(bigE, true), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6312⟩,
      ⟨[(bigE, false), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6305⟩])
    hpl H hw0 (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h hwf hm hmem hrsp hax ↦ h.quiet hwf hm hmem hrsp hax)
    hwT hwL (fun lf hlf ↦ ?_) ⟨hT0, hT0ax⟩ ⟨hT2, hT2ax, hT2dx⟩ ⟨hL0, hL0ax⟩ ⟨hL3, hL3ax, hL3di⟩
    P1 hpc1 (y := x.lane.toBitVec) (fun m ex ret _ hk ↦ (hk .rbx (by simp [kept])).trans
      ((k1 .rbx (by simp [kept])).trans hx))
    ((hm1.regs .rcx _ e1cx).trans hmask) ((hm1.regs .rdx _ e1dx).trans hn)
    ((hm1.regs .rsi _ e1si).trans ((shAt_eval hco hn _).trans (by rw [hy])))
    ((hm1.regs .r8 _ e1r8).trans h56)
    ((hm1.regs .rdi _ e1di).trans ((homeAt_eval hco hn _).trans (by rw [hy])))
    (fun st' hpc' P' _ hk hf ↦ miss st' hpc' P' (fun r hr ↦ (hk r hr).trans (k1 r hr))
      (by simpa only [kOf_lane] using hf))
    (fun lf hlf m ex st' e Pm _ hk hwfm ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  have hf' : z.s.mem.g.index.find x = some e := by simpa only [kOf_lane] using hf
  have hbig : bigE.eval (genv z m ex 0) = !decide (e < 268435456) := by
    show (!CmpOp.apply .ult .W32 ((genv z m ex 0).load 3 8 4) (BitVec.ofNat 64 268435456)) = _
    rw [hexp, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega),
      Nat.mod_eq_of_lt he32]
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  all_goals
    have P3 : GI z st'.data := Pm.quiet hwfm hm3 l1mem l1rsp l1ax
    have k3 : ∀ r ∈ kept, reg st'.data r = reg z.m0 r := fun r hr ↦
      (hm3.regs r _ (l1keep r hr)).trans ((hk r (List.mem_cons_of_mem _ hr)).trans
        (k1 r (List.mem_cons_of_mem _ hr)))
    have h12 : reg st'.data .r12 = BitVec.ofNat 64 e := (hm3.regs .r12 _ l1r12).trans hexp
  · have hb : bigE.eval (genv z m ex 0) = true := hc.1
    rw [hbig] at hb
    exact found st' e (.inr ⟨hpc3, by simpa using hb⟩) P3 k3 h12 hf'
  · have hb : bigE.eval (genv z m ex 0) = false := hc.1
    rw [hbig] at hb
    exact found st' e (.inl ⟨hpc3, by simpa using hb⟩) P3 k3 h12 hf'

end

end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA
