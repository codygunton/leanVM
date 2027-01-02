module

public import ProverAsm.Whir.Rec.Sparse.Steps
public import ProverAsm.Whir.Rec.Sparse.Walks4
import all ProverAsm.Whir.Rec.Sparse.Walks4
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: the table's buffer and the last passes' closure's data (x86-64)

`kept_taken`: from directive 6712 to 6750, where the code dispatches the last passes. `env2`: the ten places of the frame whose addresses the closure's data at `3136(%rsp)` has.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat eq_nat)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The places whose addresses the last passes' closure has, in the order of its data. -/
def env2 : List Nat := [456, 600, 376, 336, 2088, 840, 288, 552, 744, 2096]

def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 296, 320)]
def limQ : List (Nat × Nat × Nat) := [(0, 752, 760), (0, 3144, 3224)]

end

public section

theorem site_kept : (6725, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem env2_words : ((List.range 10).all fun i ↦ hasWord kB xB.S1 0 (3136 + 8 * i + 8) (.ptr 0 ((env2.getD i 0 + 8 : Nat) : Int))) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop} {μ : Nat}

/-- **The table's buffer is there**, for `2 ^ μ` elements, and the closure's data: the layers' places at 288, the ten addresses at 3136. -/
theorem kept_taken (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data)
    (hμ : μ ≤ 30) (w160 : FrWord m0 160 μ st.data) (hpc : st.pc = Host.addrOf (k + 6712)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' v, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((v, 24 * 2 ^ μ) :: own) (L ++ frOf limP ++ frOf limQ) st'.data → FrSame m0 recFrame frN (frOf limP ++ frOf limQ) st.data.dmem st'.data.dmem →
      OwnSame own st.data.dmem st'.data.dmem → (v, 24 * 2 ^ μ) ∉ own → v.toNat % 8 = 0 → Ws m0 [(288, (fr m0 840).toNat), (296, (fr m0 256).toNat), (304, (fr m0 136).toNat), (744, v.toNat)] st'.data →
      (∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env2.getD i 0)).toNat st'.data) → reg st'.data .r12 = v → st'.pc = Host.addrOf (k + 6750) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hpow : 2 ^ μ < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ μ := Nat.two_pow_pos _
  have e24 : BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 μ) = BitVec.ofNat 64 (24 * 2 ^ μ) := by rw [shl_nat 24 (by omega)]
  have hA1 : WideAt m0 recFrame [] kA (gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 μ]) := rfl
  refine C.go hM hpc hr xA (A := kA) (g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 μ]) (es := []) hA1 noExtra ⟨.inl rfl, trivial⟩ ⟨⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 160 (BitVec.ofNat 64 μ).toNat st.data; rwa [nat64 (by omega)]⟩⟩, trivial⟩
    ⟨rfl, trivial⟩ ⟨fun s1 hh1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, f1, o1, fw1, rg1, -⟩ := C.end0 hM hh1 noExtra hA1 (recFrame + 8) 0 rfl (by omega) limP (by decide +kernel) (by decide)
  have W1 : Ws m0 [(288, (fr m0 840).toNat), (296, (fr m0 256).toNat), (304, (fr m0 136).toNat)] s1.data := by
    have a1 := fw1 (o := 288) (v := .ptr 0 ((840 + 8 : Nat) : Int)) (by decide +kernel)
    have a2 := fw1 (o := 296) (v := .ptr 0 ((256 + 8 : Nat) : Int)) (by decide +kernel)
    have a3 := fw1 (o := 304) (v := .ptr 0 ((136 + 8 : Nat) : Int)) (by decide +kernel)
    rw [wide_ptr hA1] at a1 a2 a3
    exact .cons a1 (.cons a2 (.cons a3 .nil))
  refine C.alloc halloc hSr site_kept hM1 hh1.2.2.1 hh1.2.2.2 hr1 (n := 24 * 2 ^ μ) (by omega) ((congrArg BitVec.toNat ((rg1 .rdi rfl).trans e24)).trans (nat64 (by omega))) (rg1 .rsi rfl)
    (fun s2 σ2 hM2 hpc2 h0 sk2 hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 sk2 hpc2 h0 hal8 hno hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax]
  · refine C.go hM2 hpc2 (.refl s2) xB (A := kB) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), trivial⟩ trivial ⟨trivial, trivial, trivial⟩ ⟨fun s3 h3 hr3 ↦ ?_, fun s3 h3 _ ↦ absurd ((is_eq h3.2.1.1).mp ((and_same _).trans h0)) (by decide), trivial⟩
    obtain ⟨hM3, -, -, -, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    exact C.go hM3 h3.2.2 hr3 xR (A := kR) (g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) (es := []) rfl noExtra ⟨.inl rfl, trivial⟩ trivial ⟨rfl, trivial⟩
      ⟨fun s4 h4 hr4 ↦ .done _ (stop _ (hstop s4 hr4 (.inl ⟨h4.2.2.1, by rw [show reg s4.data .rdi = _ from h4.1.regs .rdi _ rfl]; show BitVec.ofNat 64 8 ≠ 0; decide⟩))), trivial⟩
  have hA2 : WideAt m0 recFrame [] kB g2 := rfl
  refine C.go hM2 hpc2 hr2 xB (A := kB) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), trivial⟩ trivial ⟨trivial, trivial, trivial⟩ ⟨fun s3 h3 _ ↦ absurd ((and_same _).symm.trans ((is_eq h3.2.1.1).mpr rfl)) h0, fun s3 h3 hr3 ↦ ?_, trivial⟩
  obtain ⟨hM3, f3, o3, fw3, rg3, -⟩ := C.end0 hM2 h3 noExtra hA2 recFrame 8 rfl (by omega) limQ (by decide +kernel) (by decide)
  have E3 : ∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env2.getD i 0)).toNat s3.data := fun i hi ↦ by
    have := fw3 (List.all_eq_true.mp env2_words i (List.mem_range.mpr hi))
    rwa [wide_ptr hA2 (env2.getD i 0)] at this
  have W2 := (W1.keep sk2.1 rfl).keep f3 rfl
  have f13 := (f1.trans sk2.1).trans f3
  rw [List.append_nil] at f13
  exact cont s3 σ2 _ hM3 f13 ((o1.trans sk2.2).trans (o3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb)) hno hal8 (W2.append (.cons (fw3 (o := 744) (v := .var 18) (by decide +kernel)) .nil)) E3 (rg3 .r12 rfl) h3.2.2 hr3

end

#guard_axioms kept_taken

end

end ProverAsm.Whir.Rec.Sparse
