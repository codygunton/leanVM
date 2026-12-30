module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Cell
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Cache
import ProverAsm.Heavy

/-!
# `heap_base::<Segment>` meets `HeapBaseSpec` (x86-64)

The run: the pushes (`wEnt`); the cell in `own.0` read in place (`own0`), any other's `slot`
(`slot34`) and `observe`'s end from it (`cell60`), past the pages a panic; then from `observe`'s
end (`obsDone`) the word outside `K` returns `NotInK` (`notK_ret`), else the shared index
(`key_probe`), the cache and `GPow::find` (`cache_find`). `heap_base_spec`: the run's `Goal` is
`HeapBaseSpec`'s postcondition (`res_spec`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverAsm.Statement.RawVec (eventGrowOneSym)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (inK)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **From `observe`'s end**: the word outside `K` returns `NotInK`; in `K`, the shared index,
then the cache and `GPow::find`. -/
theorem obsDone (hp : Placed code k) (P : c.Pre) (hF : FindE c.E c.rt c.T) (hI : CacheInsertE c.E c.rt c.T) {st : MachineState}
    (D : ObsDone k c st) : Eventually c.E.tr (Goal c) st := by
  obtain ⟨⟨⟨σ1, h1, tb1, B⟩, h13, -, -⟩, ⟨hpc, hk⟩ | ⟨hpc, hk⟩⟩ := D
  · exact key_probe hp P B (inK_ok hk) h13 hpc fun st' hpc' I hl ↦
      cache_find hp P hF hI I hl hpc'
  · exact notK_ret hp P B (inK_err hk) hpc

/-- **The run from the entry** to the return or a stop. -/
theorem run0 (hp : Placed code k) (P : c.Pre)
    (hO : OverE c.E c.rt c.T) (hG : GrowOneE c.E eventGrowOneSym 32 8 c.rt c.T)
    (hF : FindE c.E c.rt c.T) (hI : CacheInsertE c.E c.rt c.T) :
    Eventually c.E.tr (Goal c) ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hm, hwf⟩ := P.match_ent 0
  set env := henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) 0 with henvDef
  have H := P.call.toSegOn.held
  have hs := H.full.seg
  obtain ⟨o1, o2, -, -⟩ := hs.own
  have w224 : env.load 1 224 4 = BitVec.ofNat 64 c.s.seg.own.1.1 :=
    LoopEnv.load_of_wordAt henv_base1 o1
  have w228 : env.load 1 228 4 = BitVec.ofNat 64 c.s.seg.own.1.2 :=
    LoopEnv.load_of_wordAt henv_base1 o2
  have hcell := c.cell_lt
  have hrdx : (env.regs .rdx).toNat % 2 ^ 32 = c.cell := low32_reg _
  have hB : belowOwn0.eval env = decide (c.cell < c.s.seg.own.1.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 224 4) (env.regs .rdx)) &&
      !CmpOp.apply .eq .W32 (env.load 1 224 4) (env.regs .rdx)) = _
    rw [w224, below32 (lt_of_wordAt4 o1), hrdx]
  have hP : pastOwn0.eval env = decide (c.s.seg.own.1.2 ≤ c.cell) := by
    show (!CmpOp.apply .ult .W32 (env.regs .rdx) (env.load 1 228 4)) = _
    rw [w228, past32 (lt_of_wordAt4 o2), hrdx]
  have htr : UnOp.apply .trunc .W32 (env.regs .rdx) = BitVec.ofNat 64 c.cell := by
    apply BitVec.eq_of_toNat_eq
    rw [trunc32_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.cell < 2 ^ 64 by omega)]
    exact hrdx
  have hpg : pageOf.eval env = BitVec.ofNat 64 (c.cell / 65536) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.regs .rdx)) (BitVec.ofNat 64 16) = _
    rw [htr, shr16_eq hcell]
  have hrdx0 : ∀ {st' : MachineData}, reg st' .rdx = reg c.m0 .rdx →
      (reg st' .rdx).toNat % 2 ^ 32 = c.cell := fun h ↦ by rw [h]; exact low32_reg _
  -- Outside `own.0`: `slot`, then `observe`'s end.
  have out0 : ∀ {S : SState} {st' : MachineState}, Match env S st'.data → pushOk S = true →
      S.reg .rdx = some (.reg .rdx) → inRange c.s.seg.own.1 c.cell = false →
      st'.pc = Host.addrOf (k + 34) → Eventually c.E.tr (Goal c) st' := by
    intro S st' hm' hok hr h0 hpc'
    exact slot34 hp P hO (P.entry_body hm' hwf hok) (hrdx0 (hm'.regs _ _ hr)) h0 hpc'
      fun st2 hpc2 A ↦ cell60 hp P hG A hpc2 fun st3 D ↦ obsDone hp P hF hI D
  -- A cell in `own.0` has its page in the page table.
  have hown : pastOwn0.eval env = false → belowOwn0.eval env = false → c.s.own c.cell = true := fun h1 h2 ↦ by
    rw [hP] at h1; rw [hB] at h2
    have h1 := of_decide_eq_false h1
    have h2 := of_decide_eq_false h2
    have hin : inRange c.s.seg.own.1 c.cell = true := by
      rw [inRange_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [SegMem.own, hin]
  have hpage : c.s.own c.cell = true → c.cell / 65536 < c.n := fun h ↦ by
    have h' : c.cell < 65536 * c.n := P.acc.seg.paged c.cell h
    omega
  obtain ⟨ok0, ok1, -, ok3⟩ := wEnt_leaf
  obtain ⟨rdx0, rdx1⟩ := wEnt_regs
  obtain ⟨rax3, rcx3, rdx3⟩ := wEnt_S3
  refine walk_in (st := ⟨c.m0, Host.addrOf (k + 0)⟩) P.acc.ok hp wEnt_run hwf (henv_in0 P.base0)
    ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · -- Below `own.0`.
    have hb : belowOwn0.eval env = true := hc.1
    rw [hB] at hb
    refine out0 hm' ok0 rdx0 ?_ hpc'
    rw [inRange_iff]
    have := of_decide_eq_true hb
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · -- Past `own.0`.
    have hq : pastOwn0.eval env = true := hc.1
    rw [hP] at hq
    refine out0 hm' ok1 rdx1 ?_ hpc'
    rw [inRange_iff]
    have := of_decide_eq_true hq
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · -- Past the pages: excluded.
    obtain ⟨hpo, hq, hb, -⟩ := hc
    have hpo' : pageOut.eval env = true := hpo
    have hn80 : env.load 1 80 8 = BitVec.ofNat 64 c.n := LoopEnv.load_of_wordAt henv_base1 H.full.pages.2
    have hnlt : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt H.full.pages.2) (by norm_num)
    rw [show pageOut.eval env = !CmpOp.apply .ult .W64 (pageOf.eval env) (env.load 1 80 8)
      from rfl, hpg, hn80, LoopEnv.ult_eval (by omega) hnlt, decide_eq_true (hpage (hown hq hb))] at hpo'
    cases hpo'
  · -- `own.0`: the cell in place.
    have hown := hown hc.2.1 hc.2.2.1
    have hpage := hpage hown
    refine Eventually.bindR (own0 hp P (P.entry_body hm' hwf ok3) hpc'
      ((hm'.regs _ _ rax3).trans hpg) ((hm'.regs _ _ rcx3).trans htr) ?_ hpage hown)
      fun st3 D ↦ obsDone hp P hF hI D
    rw [show reg st'.data .rdx = env.load 1 72 8 from hm'.regs _ _ rdx3,
      LoopEnv.load_of_wordAt (o := 72) henv_base1 H.full.pages.1, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

/-- **`heap_base::<Segment>` meets `HeapBaseE`** under a run with `T + 80` bytes of stack, `T` the
callees', given the contracts of `Segment::over`,
`grow_one<Event>`, `GPow::find` and the cache's insert. -/
theorem heap_base_spec (hp : Placed code k) {E : RunCfg} (hR : E.Ok) {T : Nat} (hO : OverE E E.rt T)
    (hG : GrowOneE E eventGrowOneSym 32 8 E.rt T) (hF : FindE E E.rt T) (hI : CacheInsertE E E.rt T) :
    HeapBaseE E E.rt (T + 80) := by
  intro σ h s pg pgt ga n gh tb m0 ⟨hpre, hin, hout, hcs, hroom⟩
  let c : Ctx := ⟨E, T, σ, h, s, pg, pgt, ga, n, gh, tb, m0⟩
  have P : c.Pre := ⟨hpre, hR, hin, hout, hcs, hroom⟩
  rw [show Kraken.label! heapBaseLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (run0 (c := c) hp P hO hG hF hI).monoR fun st hst ↦ hst.imp
    (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, res_spec c st.data h3⟩) id

end

#guard_axioms heap_base_spec

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
