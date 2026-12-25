module

public import ProverX64V3Clmul.Ntt.Gathered.Drains
public import ProverX64V3Clmul.Ntt.Gathered.Facts
public meta import ProverX64V3Clmul.Ntt.Gathered.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s task closure: the two gathers

`Ok.s245` (the replicas, to the scratch), `Ok.s497` (in place, to the stage): the gathers' fields of `Iface.Inner`: the
buffer holds the source's group, none of its cells done yet. The replicas' loop leaves at directive `257` (`c257`); the
code reloads four registers up to `c262`.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- **The replicas' loop done** (directive `257`). -/
def c257 : Cut2 := base 257 [] (blkWords ++ [⟨0, 160, 8, .var 43⟩])

/-- The facts at `c257`: `P262`'s, less the registers read after it. -/
def GCtx.P257 [Kraken.Labels] (x : GCtx) (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  x.AtB t b l g ∧ x.src = .replicas ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DU t (b + 1)) l d ∧
    x.GrpU x.G0 b t (g 33) d.dmem ∧ g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow

/-- The registers read from `257` to `262`: the window's words' address, the pass's words a row, the step. -/
def σ257 : List (Nat × Sym) := [(53, .load 7 0 8), (47, .load 4 96 8), (54, .load 4 136 8)]

sym_walk w257 := run code jt [262] c257.i c257.S

end

public section

namespace GCtx

section
variable {x : GCtx}

/-- A block's group is not done before the block. -/
theorem du_not (hok : x.gp.Ok) {b b' t : Nat} (ht : t < x.gp.step) (hb : b < b') :
    ∀ y < 2 ^ x.gp.g * 1 * x.n, ¬ x.DU t b' (rowR x.gp b t y) (y % x.n) := fun y hy h ↦ by
  rw [Nat.mul_one] at hy
  have hg := x.gp.group_row hok.layer_g b t _ ht (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy))
  unfold DU rowR at h
  rw [hg.1, hg.2.1] at h
  omega

/-- The replicas are the window's own rows. -/
theorem G0_replicas (h : x.src = .replicas) (p j : Nat) : x.f0 p j = x.G0 p j := by
  unfold G0 GArgs.srcM
  rw [h]
  rfl

/-- In place, the replicas of the first block are its rows. -/
theorem G0_inPlace (hok : x.gp.Ok) (h : x.src = .inPlace) {t i : Nat} (ht : t < x.gp.step) (hi : i < 2 ^ x.gp.g)
    (j : Nat) : x.f0 (x.rowU x.gp.firstBlock t i) j = x.G0 (x.rowU x.gp.firstBlock t i) j := by
  unfold G0 GArgs.srcM
  rw [h]
  show _ = x.f0 (x.gp.firstRow + x.rowU x.gp.firstBlock t i % x.gp.B) j
  rw [(x.gp.group_row hok.layer_g x.gp.firstBlock t i ht hi).2.2.1]
  have : x.gp.firstBlock * x.gp.B = x.gp.firstRow := Nat.div_mul_cancel hok.first
  unfold rowU
  rw [this, Nat.add_assoc]

end

section
variable [Host] {x : GCtx} (hx : x.Ok) {k : Nat} (hp : Placed code k) (hcpy : MemcpySpec x.Sc)
include hx hp

/-- From the loop's exit to the group's transform. -/
theorem Ok.s257 : ∀ t b l, InnerSpec k x c257 (x.P257 t b l) c262 (x.P262 t b l) := fun t b l g st hA ↦ by
  obtain ⟨hAt, hsrc, h43, ⟨len, hr, hl⟩, hG, h44, h45, h46⟩ := hA.p
  have hg := hAt.1.1
  refine hA.walk hp w257 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, hx.edge hA hg hr hm hpc (σ := σ257)
    (by decide +kernel) (by decide +kernel) fun _ hr' ↦ ?_⟩, trivial⟩
  have hd := hm.dmem_eq_ro hA.wf rfl
  have hld := hx.ld (k := k) (c := c257) rfl hg hr
  have he : ∀ j, σ257.lookup j = none → gOf σ257 (c257.envAt k g st.data) j = g j := fun j hj ↦ gOf_none hj
  have hlow : ∀ j < 43, gOf σ257 (c257.envAt k g st.data) j = g j := fun j hj ↦ he j (by
    simp only [σ257, List.lookup_cons, List.lookup_nil]
    rw [show (j == 53) = false from beq_false_of_ne (by omega), show (j == 47) = false from beq_false_of_ne (by omega),
      show (j == 54) = false from beq_false_of_ne (by omega)])
  refine ⟨hAt.congr hlow, hsrc, (he 43 rfl).trans h43, ⟨len, hr', hl⟩, ?_, hld.w,
    hld.pass (96, x.gp.numNtts) (by simp [gpassWords]), hld.pass (136, x.gp.step) (by simp [gpassWords]),
    (he 44 rfl).trans h44, (he 45 rfl).trans h45, (he 46 rfl).trans h46⟩
  rw [hlow 33 (by decide), hd]
  exact hG

include hcpy

/-- **The replicas' gather.** -/
theorem Ok.s245 : ∀ t b l, InnerSpec k x c245 (x.P245 t b l) c262 (x.P262 t b l) := fun t b l g st hA ↦ by
  obtain ⟨hAt, hsrc, h43, ⟨len, hr, hl⟩, h50, h51, h52, h47, h48, h44, h45, h46⟩ := hA.p
  obtain ⟨⟨hg, hv, hch, hst, ht0, ht1, h40⟩, hb1, hb2, -⟩ := id hAt
  have ht := hx.res_lt ht1 hst
  have geo := geoU hx.gpOk (b := b) (t := t) (Nat.one_mul x.gp.numNtts) Nat.one_pos hx.nPos (mem_blk hb1 hb2) ht
  have hu := stage_r hsrc
  have hb := hx.scrBf hr hl hv hb2 (.inl hu) (width_u hst)
  have e : 2 ^ x.gp.g * 1 * x.n = 2 ^ x.gp.g * x.n := by rw [Nat.mul_one]
  have hb0 := base_rsG (k := k) (c := c245) rfl hg st.data (r := 0) rfl
  have r12 : reg st.data .r12 = g 50 := At2_reg (r := .r12) (v := .var 50) hA rfl
  have r13 : reg st.data .r13 = g 51 := At2_reg (r := .r13) (v := .var 51) hA rfl
  have r15 : reg st.data .r15 = g 52 := At2_reg (r := .r15) (v := .var 52) hA rfl
  have r14 : reg st.data .r14 = g 47 := At2_reg (r := .r14) (v := .var 47) hA rfl
  have rbx : reg st.data .rbx = g 48 := At2_reg (r := .rbx) (v := .var 48) hA rfl
  refine (hx.gaSeg hp hA rfl hg hr (B := c257) (P' := x.P257 t b l) cGaReplicas hcpy (by decide +kernel)
    (by decide +kernel)
    rfl rfl geo (by rw [e]; exact hb) (du_not hx.gpOk ht (Nat.lt_succ_self b))
    ⟨(At2_reg hA rfl).trans (rsp_eval hb0), fun r hr ↦ ?_, fun h ↦ (by cases h), fun _ ↦ r14.trans h47,
      (r12.trans h50).trans ?_, r13.trans h51, (r15.trans h52).trans ?_⟩
    (rw := fun _ ↦ 0) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ (by cases h)) (fun _ h ↦ (by cases h))
    fun st' h1 h2 h3 ↦ ⟨fun p hp ↦ ?_, hAt, hsrc, h43, ⟨len, h1, hl⟩, ?_, h44, h45, h46⟩).bind
    fun st1 ⟨g1, h1⟩ ↦ hx.s257 hp t b l g1 st1 h1
  · cases hr
    exact rbx.trans h48
  · rw [scratchLen_eq hb2 (.inl hu) (width_u hst)]
  · show x.w + _ = _
    rw [show x.rowU b t 0 = b * x.gp.B + t by simp [rowU], Nat.add_zero]
  · obtain rfl := List.mem_singleton.mp hp
    exact h3.trans (rsp_eval (base_rsG (k := k) (c := c257) rfl hg st'.data (r := 0) rfl)).symm
  · rw [e] at h2
    exact grpU_of h2 fun i _ j ↦ G0_replicas hsrc _ _

/-- **The in-place gather.** -/
theorem Ok.s497 : ∀ t l, InnerSpec k x c497 (x.P497 t l) c511 (x.P511 t l) := fun t l g st hA ↦ by
  obtain ⟨hAt, hsrc, ⟨len, hr, hl⟩, h50, h51, h52, h47, h48⟩ := hA.p
  obtain ⟨hg, hv, hch, hst, ht0, ht1, h40⟩ := id hAt
  have ht := hx.res_lt ht1 hst
  have hB : 0 < x.gp.B := Nat.two_pow_pos _
  have hb2 : x.gp.firstBlock < x.hiB := by
    have : 0 < x.gp.held / x.gp.B := Nat.div_pos (Nat.le_of_dvd hx.geo.held hx.gpOk.held) hB
    unfold GArgs.hiB GArgs.nB; omega
  have geo := geoU hx.gpOk (b := x.gp.firstBlock) (t := t) (Nat.one_mul x.gp.numNtts) Nat.one_pos hx.nPos
    (mem_blk (Nat.le_refl _) hb2) ht
  have hu := stage_i hsrc
  have hb := hx.stgBf hr hl hv hu (width_u hst)
  have e : 2 ^ x.gp.g * 1 * x.n = 2 ^ x.gp.g * x.n := by rw [Nat.mul_one]
  have hb0 := base_rsG (k := k) (c := c497) rfl hg st.data (r := 0) rfl
  have r12 : reg st.data .r12 = (Kraken.Labels.label! "memcpy").toBitVec :=
    At2_reg (r := .r12) (v := .label "memcpy") hA rfl
  have rbp : reg st.data .rbp = g 50 := At2_reg (r := .rbp) (v := .var 50) hA rfl
  have r13 : reg st.data .r13 = g 51 := At2_reg (r := .r13) (v := .var 51) hA rfl
  have r15 : reg st.data .r15 = g 52 := At2_reg (r := .r15) (v := .var 52) hA rfl
  refine hx.gaSeg hp hA rfl hg hr (B := c511) (P' := x.P511 t l) cGaStage hcpy (by decide +kernel) (by decide +kernel)
    rfl rfl geo (by rw [e]; exact hb) (du_not hx.gpOk ht hb2)
    ⟨(At2_reg hA rfl).trans (rsp_eval hb0), fun r hr ↦ (by cases hr), fun _ ↦ r12, fun h ↦ (by cases h),
      (rbp.trans h50).trans ?_, r13.trans h51, (r15.trans h52).trans ?_⟩
    (rw := fun o ↦ if o = 16 then g 47 else g 48) (fun o ho ↦ ?_) (fun _ h ↦ (by cases h; exact h47))
    (fun _ h ↦ (by cases h; exact h48))
    fun st' h1 h2 h3 ↦ ⟨fun p hp ↦ ?_, hAt, hsrc, ⟨len, h1, hl⟩, ?_⟩
  · rw [stageLen_eq hu (width_u hst)]
  · show x.w + _ = _
    rw [show x.rowU x.gp.firstBlock t 0 = x.gp.firstBlock * x.gp.B + t by simp [rowU], Nat.add_zero]
  · have ho' : o = 16 ∨ o = 32 := by simpa [GatherSite.reads, gaStage] using ho
    rcases ho' with rfl | rfl
    · exact hx.word hA rfl hg (v := .var 47) (by decide +kernel) (by decide)
    · exact hx.word hA rfl hg (v := .var 48) (by decide +kernel) (by decide)
  · obtain rfl := List.mem_singleton.mp hp
    exact h3.trans (rsp_eval (base_rsG (k := k) (c := c511) rfl hg st'.data (r := 0) rfl)).symm
  · rw [e] at h2
    exact grpU_of h2 fun i hi j ↦ G0_inPlace hx.gpOk hsrc ht hi j

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
