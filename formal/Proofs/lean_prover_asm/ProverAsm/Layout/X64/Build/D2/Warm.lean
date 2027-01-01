module

public import ProverAsm.Layout.X64.Build.D2.Cold
public import ProverAsm.Layout.X64.Build.Disp.NewPool

/-!
# The pad tail's dispatch after the pool's setup (x86-64)

`TailOn.restart`: D2's facts at the test of `POOL`, from the start with no pool, hold after the setup from the start
that
has the pool. `d2_warm`: from the instruction after the test (1069) with the new pool to D2's end (1552).
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Runtime.X64.DispSite (keptRegs)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {cold : Option Nat} {rt rt₀ : Runtime} {S Sd : Nat} {σ0 σ1 σ σ' : RtState} {T T0 : Nat}
  {pool wp cell pool0 wp0 cell0 tb : BitVec 64} {sc sc0 : Scratches} {a : BuildArgs} {k kt : Nat} {m0 m1 : MachineData}
  {g : Nat → BitVec 64} {d e : MachineState}

/-- **A kept block with a byte** is live at the test and was not at the start. -/
theorem TailOn.kept {J : Nat} {it : BitVec 64} {x : MachineData}
    (H : TailOn cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb it m0 σ J g x) {y : BitVec 64 × Nat} (hy : y ∈ keptB g)
    (h0 : 0 < y.2) : y ∈ σ.live ∧ y ∉ σ0.live := by
  obtain ⟨wins, placed, -, -, -, σc, dc, ba, hb, hl, -⟩ := H.rest
  have hm : y ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)) := by
    simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [blocksE]
  exact ⟨hl y hm h0, (hb.fresh y hm h0).2.1⟩

/-- **D2's facts after the setup**, from the start with the pool. -/
theorem TailOn.restart (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data)
    (hT : threadsOf cold T0 = T)
    (H : TailOn cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb (tb + addrOf inTaskDtpoffLabel) m0 σ 0 g d.data) :
    TailT none rt S σ1 T pool wp cell sc a k tb m1 0 g e.data := by
  subst hT
  have pos : ∀ {y : BitVec 64 × Nat} {q : BitVec 64}, InRange y.1 y.2 q → 0 < y.2 := fun hq ↦
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _)
  have same : ∀ y ∈ keptB g, ∀ q, InRange y.1 y.2 q → e.data.dmem.get? q = d.data.dmem.get? q := fun y hy q hq ↦ by
    obtain ⟨h1, h2⟩ := H.kept hy (pos hq)
    exact ((N.fresh y h1 h2).2.2 q hq).2
  obtain ⟨wins, placed, h1, h2, h3, σc, dc, ba, hb, hl, hs⟩ := H.rest
  have hlv : ∀ y ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)), 0 < y.2 → y ∈ σ'.live := fun y hy h0 ↦
    (N.fresh y (hl y hy h0) (hb.fresh y hy h0).2.1).1
  exact ⟨N.baseK H.base (N.df.trans H.base.base.1.symm) (same (gbOf g) List.mem_cons_self),
    ⟨wins, placed, h1, h2, h3, σ', e.data, ba, σ',
      N.bufMem hb hl (fun y hy h0 ↦ (N.past.rt.1.2.1.2.2 y (hlv y hy h0)).1)
        (fun y hy q hq ↦ (same y hy q hq).trans (hs y hy q hq)) bufsAt_bufs0,
      N.past.toL N.pre, hlv, fun _ _ _ _ ↦ rfl⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **D2's cut at the test**, after the setup and from the start with the pool: the setup keeps its registers. -/
theorem cut_restart (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data)
    (hT : threadsOf cold T0 = T)
    (hA : AtT k m0 c1066 (TailOn cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb
        (tb + addrOf inTaskDtpoffLabel) m0 σ 0) g d) :
    AtT k m1 c1066 (TailT none rt S σ1 T pool wp cell sc a k tb m1 0) g ⟨e.data, Host.addrOf (k + 1066)⟩ := by
  refine N.cut hA rfl rfl rfl (by decide) (by decide +kernel) hA.p.base rfl (fun p hp ↦ ?_) N.keep N.mapped
    (fun y hy q hq ↦ ?_) (hA.p.restart N hT)
  · simp only [c1066, cutD2, toT, cutB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, N.rsp.trans (rsp_cut hA rfl rfl).symm⟩
    all_goals exact ⟨rfl, rfl, N.regs _ (by simp [keptRegs])⟩
  · obtain ⟨h1, h2⟩ := hA.p.kept hy (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _))
    obtain ⟨l1, -, l3⟩ := N.fresh y h1 h2
    exact ⟨(l3 q hq).2, BarFix.mapped (N.past.rt.1.2.1.2.2 y l1).1 hq⟩

/-- **D2 with the pool that its own dispatch set up**: from the instruction after the test (1069) to D2's end (1552). -/
theorem d2_warm (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data) (hT : threadsOf cold T0 = T)
    (hA : AtT k m0 c1066 (TailOn cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb (tb + addrOf inTaskDtpoffLabel) m0 σ 0) g d)
    (h0 : 0 < (g 183).toNat) (hpc : e.pc = Host.addrOf (k + 1069)) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) :
    Eventually (step1 Host.exe) (EndAt none rt S σ1 T pool wp cell sc a k tb m1) e := by
  have hx := pub_at (i := 1069) site2c_ok site2c_on hp hpT N.pre N.two hd hbud hSd (cut_restart N hT hA) h0
  rwa [show (⟨e.data, Host.addrOf (k + 1069)⟩ : MachineState) = e from by rw [← hpc]] at hx

end

end

#guard_axioms TailOn.restart
#guard_axioms d2_warm

end ProverAsm.Layout.X64.Build.D2
