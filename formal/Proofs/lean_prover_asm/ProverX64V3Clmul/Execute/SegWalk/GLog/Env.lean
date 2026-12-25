module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public import ProverX64V3Clmul.Execute.SegWalk.Handler
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the walks' environment

A walk of a copy starts at a machine `m` of the handler's context `z` (RSP `R`): its environment
(`genv`) has the frame from `R - 8`, the segment and the shared `GPow` as regions `0` to `2`, then
the walk's own (`ex`, read-only). `GWords`: the words the walks know (`gWords`).

- `genv_wf`: the environment is well formed, given the extra regions' facts;
- `genv_match`: the machine matches the walk's state `gS`, given its registers and aliases.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

@[expose] public section

/-- The fixed regions: the frame from `R - 8`, the segment, the `GPow`. -/
def gRegs (z : HCtx) : List Region :=
  [(z.R - 8#64, frameRegBytes), (z.sa, segBytes), (z.ga, gpowBytes)]

/-- **A walk's environment** at `m`, its own regions `ex`. -/
def genv [Kraken.Labels] (z : HCtx) (m : MachineData) (ex : List Region) (ret : BitVec 64 := 0) :
    Env :=
  LoopEnv.env m (gRegs z) ex (gRo ex.length) ret

/-- **The words the walks know** in `d`: the segment at `0(%rsp)`, the cache at `496(%rsp)`, the
`GPow` at the segment's `184`. -/
structure GWords (z : HCtx) (d : DataMem) : Prop where
  seg : WordAt d z.R 8 z.sa.toNat
  cache : WordAt d (z.R + 496#64) 8 (z.sa + 192#64).toNat
  gpow : WordAt d (z.sa + 184#64) 8 z.ga.toNat

end

public section

variable [Kraken.Labels] {z : HCtx} {m : MachineData}

omit [Kraken.Labels] in
theorem gRegs_sizes (z : HCtx) : gSizes = (gRegs z).map (·.2) := rfl

theorem genv_base0 {ex : List Region} {ret : BitVec 64} : (genv z m ex ret).base 0 = z.R - 8#64 :=
  LoopEnv.env_base (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl)

theorem genv_base1 {ex : List Region} {ret : BitVec 64} : (genv z m ex ret).base 1 = z.sa :=
  LoopEnv.env_base (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl)

theorem genv_base2 {ex : List Region} {ret : BitVec 64} : (genv z m ex ret).base 2 = z.ga :=
  LoopEnv.env_base (show (gRegs z)[2]? = some (z.ga, gpowBytes) from rfl)

/-- An extra region's base. -/
theorem genv_base_ex {ex : List Region} {ret : BitVec 64} {j : Nat} {r : Region}
    (hj : ex[j]? = some r) : (genv z m ex ret).base (3 + j) = r.1 := by
  refine Env.base_eq (n := r.2) ?_
  change (gRegs z ++ ex)[3 + j]? = some (r.1, r.2)
  rw [List.getElem?_append_right (by simp [gRegs]), show 3 + j - (gRegs z).length = j by
    simp [gRegs], hj]

/-- **The fixed regions**, from the handler's frame: data memory, not wrapping, pairwise apart. -/
theorem gRegs_ok (H : HFrame z) {d : DataMem} (hd : ∀ p, (z.m0.dmem.get? p).isSome →
    (d.get? p).isSome) :
    (∀ r ∈ gRegs z, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2) ∧
      ∀ (i j : Nat) (a b : Region), i ≠ j → (gRegs z)[i]? = some a → (gRegs z)[j]? = some b →
        Apart a.1 a.2 b.1 b.2 := by
  have hS : (z.sa, segBytes) ∈ segRegions z.sa z.ga z.pgt z.n z.pg z.h z.gh z.s.mem.g :=
    List.mem_cons_self
  have hG : (z.ga, gpowBytes) ∈ segRegions z.sa z.ga z.pgt z.n z.pg z.h z.gh z.s.mem.g :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hmS : Mapped z.m0.dmem z.sa segBytes := H.on.held.mapped _ List.mem_cons_self
  have hmG : Mapped z.m0.dmem z.ga gpowBytes :=
    H.on.held.mapped _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hSG : Apart z.sa segBytes z.ga gpowBytes := by
    have := H.on.held.disj.2
    unfold segRegions at this
    exact (List.pairwise_cons.mp this).1 _ List.mem_cons_self
  refine ⟨fun r hr ↦ ?_, fun i j a b hij ha hb ↦ ?_⟩
  · simp only [gRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨fun i hi ↦ hd _ (H.frame.mapped i hi), H.frame.noWrap⟩
    · exact ⟨fun i hi ↦ hd _ (hmS i hi), H.on.held.disj.1 _ hS⟩
    · exact ⟨fun i hi ↦ hd _ (hmG i hi), H.on.held.disj.1 _ hG⟩
  · have hFS := H.frame.seg _ hS
    have hFG := H.frame.seg _ hG
    have hi : i < 3 := (List.getElem?_eq_some_iff.mp ha).1
    have hj : j < 3 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases i <;> interval_cases j <;>
      simp only [gRegs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb <;>
      subst ha <;> subst hb
    all_goals first
      | exact absurd rfl hij | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
      | exact hSG | exact hSG.symm

/-- **A walk's environment is well formed**: its own regions data memory, not wrapping, apart
from the fixed ones (all read-only). -/
theorem genv_wf (H : HFrame z) (hd : ∀ p, (z.m0.dmem.get? p).isSome → (m.dmem.get? p).isSome)
    {ex : List Region} {ret : BitVec 64} (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfx : ∀ e ∈ ex, ∀ r ∈ gRegs z, Apart e.1 e.2 r.1 r.2) : (genv z m ex ret).WFRo := by
  obtain ⟨hfix, hfap⟩ := gRegs_ok H hd
  refine LoopEnv.env_wf hfix hfap hex hfx fun j j' e e' hne hro he he' ↦ ?_
  exfalso
  have hj : j < ex.length := (List.getElem?_eq_some_iff.mp he).1
  have hj' : j' < ex.length := (List.getElem?_eq_some_iff.mp he').1
  rcases hro with h | h <;> apply h <;> simp [gRo, gRegs] <;> omega

/-- **The machine at a walk's start matches its state**: RSP `R`, the words `GWords`, the
registers `regs`, the aliases `al`. -/
theorem genv_match (hr : rspOf m = z.R) (hw : GWords z m.dmem) {ex : List Region}
    {ret : BitVec 64} {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (genv z m ex ret))
    (hal : ∀ p ∈ al, p.1.eval (genv z m ex ret) = (genv z m ex ret).base p.2.1 +
      BitVec.ofInt 64 p.2.2) :
    Match (genv z m ex ret) (gS (ex.map (·.2)) regs al) m := by
  have hp : ∀ {j : Nat} {r : Region}, (gRegs z)[j]? = some r → ∀ n : Nat,
      (Sym.ptr j (n : Int)).eval (genv z m ex ret) = r.1 + BitVec.ofNat 64 n :=
    fun hj n ↦ LoopEnv.env_ptr hj n
  have b0 : (genv z m ex ret).base 0 = z.R - 8#64 := genv_base0
  have b1 : (genv z m ex ret).base 1 = z.sa := genv_base1
  have hws0 : ∀ w ∈ gWords, ∀ i < w.n, m.dmem.get? ((genv z m ex ret).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (genv z m ex ret)) i) := by
    intro w hw' i hi
    simp only [gWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only at hi ⊢
    · rw [b0]
      refine LoopEnv.known_of_wordAt (o := 8) (by
        rw [show z.R - 8#64 + BitVec.ofNat 64 8 = z.R from BitVec.sub_add_cancel _ _]; exact hw.seg)
        ?_ hi
      rw [show (Sym.ptr 1 0).eval (genv z m ex ret) = z.sa + BitVec.ofNat 64 0 from hp (j := 1) rfl 0,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      refine LoopEnv.known_of_wordAt (o := 504) (by
        rw [show z.R - 8#64 + BitVec.ofNat 64 504 = z.R + 496#64 by
          rw [show (504 : Nat) = 8 + 496 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
            BitVec.sub_add_cancel]]
        exact hw.cache) ?_ hi
      rw [show (Sym.ptr 1 192).eval (genv z m ex ret) = z.sa + BitVec.ofNat 64 192 from
        hp (j := 1) rfl 192]
    · rw [b1]
      refine LoopEnv.known_of_wordAt (o := 184) hw.gpow ?_ hi
      rw [show (Sym.ptr 2 0).eval (genv z m ex ret) = z.ga + BitVec.ofNat 64 0 from
        hp (j := 2) rfl 0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hm := LoopEnv.env_match (m := m) (fixed := gRegs z) (ex := ex) (ro := gRo ex.length)
    (ret := ret) (gRegs_sizes z) (b0 := z.R - 8#64) (n0 := frameRegBytes) rfl
    (by rw [hr]; exact (BitVec.sub_add_cancel _ _).symm) (ws0 := gWords) (regs := regs) (ws := [])
    (al := al) (labs := []) (bd := []) hws0 (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hregs
    (fun _ h ↦ by cases h) hal
  unfold gS withX
  rw [List.length_map]
  exact ((hm.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
    (vecOk_vreg .mm2)

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
