module

public import ProverX64V3Clmul.Ntt.Gathered.Drains
public import ProverX64V3Clmul.Ntt.Gathered.Gathers
public import ProverX64V3Clmul.Ntt.Gathered.SweepLoop
public import ProverX64V3Clmul.Ntt.Gathered.SweepWalks
public import ProverX64V3Clmul.Ntt.Gathered.CutSeg
public import ProverX64V3Clmul.Ntt.Transform.ValGaWin

/-!
# `GatheredPass::run`'s task closure: the first staged block transformed in the stage

`Ok.s1029`: from the head of the inlined `run_layers` with the message's lanes in the stage (`P1029`) to its end with
the pass's layers on them (`P1203`), or a stop. The stage's rows are the model's `runGroup` of the block
(`stage_target`). `Ok.inner` collects the closure's inner segments.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunClosure0 (code)
open ProverX64V3Clmul.Ntt.HandOver (byte_of_wordOf)
open ProverX64V3Clmul.Ntt.Transform (ofLane_wordOf)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The cells of the first block's staged group of octet `o` and task `q` in the rows `F`. -/
def stageB (x : GCtx) (o q : Nat) (F : ProverAsm.Model.Ntt.Buf) : ProverAsm.Model.Ntt.Buf := fun i u ↦
  F (x.gp.firstBlock * x.gp.B + (8 * q + u / 8 % 8) + i * x.gp.step) (8 * o + u % 8)

end

public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

section
variable {x : GCtx} {o q : Nat}

/-- **The layers on the stage's cells** are the model's loop on them. -/
theorem stage_target (hok : x.gp.Ok) (h8 : 3 ≤ x.gp.logStep) (hq : q < x.gp.step / 8)
    {X : ProverAsm.Model.Ntt.Buf} (hX : ∀ i < 2 ^ x.gp.g, ∀ u < 64, X i u = stageB x o q x.G0 i u) :
    RlT x x.gp.firstBlock (stageB x o q x.LG) (x.rlTop - x.gp.layer) x.gp.layer X := by
  intro i hi u hu
  have e : x.rlTop - x.gp.layer = x.gp.g := by unfold GCtx.rlTop; omega
  have h := x.gp.runGroup_eq hok.layer_g (stageB x o q x.G0) none x.gp.firstBlock (fun u ↦ 8 * q + u / 8 % 8)
    (fun u ↦ 8 * o + u % 8) (fun u ↦ residue_lt h8 hq) x.G0 (fun _ _ _ ↦ rfl) i hi u
  refine h.symm.trans ?_
  show runLayersLoop _ x.rlTop _ _ _ (x.rlTop - x.gp.layer) _ _ _ _ _ = _
  refine runLayersLoop_congr x.gp.D x.rlTop x.gp.layer x.gp.firstBlock hok.layer_g none 64 _ _ _ _ _ _ (Nat.le_refl _)
    (fun i' hi' u' hu' ↦ ?_) i (by rw [e]; exact hi) u hu
  rw [e] at hi'
  exact ⟨(hX i' hi' u' hu').symm, (hX i' hi' u' hu').symm⟩

/-- A staged group's words are the stage's cells. -/
theorem grpS_buf {F : ProverAsm.Model.Ntt.Buf} {a : BitVec 64} {d : DataMem}
    (h : x.GrpS F x.gp.firstBlock q o a d) : ∀ i < 2 ^ x.gp.g, ∀ u < 64, bufAt d a 64 i u = stageB x o q F i u :=
  fun i hi u hu ↦ by
    unfold stageB
    rw [show u / 8 % 8 = u / 8 by omega]
    exact ofLane_wordOf (h i hi u hu)

/-- And back. -/
theorem grpS_of {F : ProverAsm.Model.Ntt.Buf} {l : BitVec 64 × Nat} {a : BitVec 64} {d : DataMem}
    (hb : Bf l d a (2 ^ x.gp.g * 64))
    (h : ∀ i < 2 ^ x.gp.g, ∀ u < 64, stageB x o q F i u = bufAt d a 64 i u) : x.GrpS F x.gp.firstBlock q o a d :=
  fun i hi u hu t ht ↦ by
    have hlt := mul_add_lt hi hu
    have ht8 : t < 8 := by rwa [toBytes_length] at ht
    have e := h i hi u hu
    unfold stageB at e
    rw [show u / 8 % 8 = u / 8 by omega] at e
    have hm : Mapped d (a + w64 (8 * (i * 64 + u))) 8 := fun j hj ↦ by
      rw [NativeRustcX64.Sym.addr_add]; exact hb.map _ (by omega)
    refine (byte_of_wordOf hm ht8).trans ?_
    rw [← List.getElem?_eq_getElem ht]
    exact congrArg (fun v : K ↦ v.toBytes[t]?) e.symm

end

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok) {k : Nat} (hp : Placed code k)
include hx

/-- The first block's index is below `2^layer`. -/
theorem Ok.fb_lt : x.gp.firstBlock < 2 ^ x.gp.layer := by
  have h1 := hx.geo.dom; have h2 := hx.geo.held; have h3 := hx.gpOk.layer_g
  show x.gp.firstRow / 2 ^ (x.gp.D - x.gp.layer) < _
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rw [← Nat.pow_add, show x.gp.layer + (x.gp.D - x.gp.layer) = x.gp.D by omega]
  omega

include hp

/-- **The inlined `run_layers`** of the first staged block, up to a stop. -/
theorem Ok.s1029 (hspec : RlSpecs x.Sc) (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k x.m0 fsz x.Out NoH c1029 (x.P1029 o q l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH c1203 (x.P1203 o q l) g' s) ∨ AtStop s)
    st := by
  obtain ⟨hF, ⟨len, hr, hl⟩, hg0, hG, h78, h79, h80⟩ := hA.p
  obtain ⟨⟨⟨⟨hg, hv, hch, hst, ho, h71, h72, h70, h77⟩, hq0, hq1, h74, h75⟩, hb1, hb2, h41, h42⟩, h43, h44, h45, h46,
    h55, h53, h47, h54, h76⟩ := id hF
  obtain ⟨-, h8⟩ := hx.staged hst
  have hq := hx.batch_lt hq1 hst
  have hu := stage_s hst
  have hbf : ∀ d : MachineData, x.RunG (x.DS o q (x.gp.firstBlock + 1)) l len busy d →
      Bf l d.dmem (g 32) (2 ^ x.gp.g * 64) := fun d hr ↦ hx.stgBf hr hl hv hu (width_s hst)
  have rax : reg st.data .rax = g 78 := At2_reg (r := .rax) (v := .var 78) hA rfl
  have rbp : reg st.data .rbp = g 79 := At2_reg (r := .rbp) (v := .var 79) hA rfl
  have r14 : reg st.data .r14 = g 80 := At2_reg (r := .r14) (v := .var 80) hA rfl
  have r12 : reg st.data .r12 = g 26 := At2_reg (r := .r12) (v := .var 26) hA rfl
  have r15 : reg st.data .r15 = g 20 := At2_reg (r := .r15) (v := .var 20) hA rfl
  have hlen : g 31 = w64 (2 ^ x.gp.g * 64) := by rw [hv.2.2.1, stageLen_eq hu (width_s hst)]
  have W := fun {o v} hw ho ↦ hx.word hA rfl hg (o := o) (v := v) hw ho
  have h0 : RlLayer x (x.DS o q (x.gp.firstBlock + 1)) l len (g 32) x.gp.firstBlock (stageB x o q x.LG) st.data.dmem
      x.gp.layer st.data := by
    refine ⟨⟨hr, (At2_reg hA rfl).trans (rsp_eval (base_rsG (k := k) (c := c1029) rfl hg st.data (r := 0) rfl)),
      r12.trans hv.1, r14.trans h80, rbp.trans h79,
      r15.trans hg.2.2.2.2.1, fun p hp ↦ ?_,
      fun _ _ ↦ rfl, fun _ h ↦ h⟩, Nat.le_refl _, by unfold rlTop; omega, rax.trans h78, _, Nat.le_refl _,
      stage_target hx.gpOk h8 hq (grpS_buf hG)⟩
    simp only [baseV, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← h78]; exact W (o := 136) (v := .var 78) (by decide +kernel) (by decide)
    · exact W (o := 336) (v := .lit 0) (by decide +kernel) (by decide)
    · exact W (o := 48) (v := .var 32) (by decide +kernel) (by decide)
    · rw [← hlen]; exact W (o := 72) (v := .var 31) (by decide +kernel) (by decide)
    · rw [← h76]; exact W (o := 224) (v := .var 76) (by decide +kernel) (by decide)
    · rw [← h43]; exact W (o := 440) (v := .var 43) (by decide +kernel) (by decide)
  refine (rl_loop hx hp cRl hbf hspec hx.fb_lt _ _ st (Nat.le_refl _) h0 hA.pc).mono fun s h ↦
    h.imp_left fun ⟨hpc, hf⟩ ↦ ⟨g, hx.arrive (sl := rlSl) hA hg hr (by decide +kernel) hpc hf.kept hf.same
      (fun p hp ↦ hp.imp_right .inl) hf.run (fun p hp ↦ ?_)
      ⟨hF, ⟨len, hf.run, hl⟩, grpS_of (hbf _ hf.run) hf.eff⟩⟩
  have hp' : p = (.rsp, .ptr 0 56) ∨ p = (.r15, .var 20) ∨ p = (.r12, .var 26) := by
    simpa [c1203, base] using hp
  rcases hp' with rfl | rfl | rfl
  · exact hf.rsp.trans (rsp_eval (base_rsG (k := k) (c := c1203) rfl hg s.data (r := 0) rfl)).symm
  · exact hf.r15.trans hg.2.2.2.2.1.symm
  · exact hf.r12.trans hv.1.symm

/-- **The inner segments** of the closure's loops, from `memcpy` and the three radix closures. -/
theorem Ok.inner (hcpy : MemcpySpec x.Sc) (hspec : RlSpecs x.Sc) : Inner k x where
  s245 := hx.s245 hp hcpy
  s497 := hx.s497 hp hcpy
  s364 := hx.s364 hp
  s431 := hx.s431 hp hcpy
  s730 := hx.s730 hp
  s776 := hx.s776 hp
  s841 := hx.s841 hp hcpy
  s905 := hx.s905 hp hcpy
  s1319 := hx.s1319 hp
  s1365 := hx.s1365 hp
  s1427 := hx.s1427 hp hcpy
  s1488 := hx.s1488 hp hcpy
  s1029 := hx.s1029 hp hspec

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
