module

public import ProverAsm.Whir.Rec.Sparse.Steps
public import ProverAsm.Whir.Rec.Sparse.Walks1
import all ProverAsm.Whir.Rec.Sparse.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: the first pass's buffer and its closure's data (x86-64)

`stage_taken`: from 4910 to 4949, where the code dispatches the first pass. `env1`: the ten places of the frame whose addresses the closure's data at `3136(%rsp)` has.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat eq_nat)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The places whose addresses the first pass's closure has, in the order of its data. -/
def env1 : List Nat := [2096, 376, 608, 944, 1168, 936, 456, 600, 952, 2088]

def limK : List (Nat × Nat × Nat) := [(0, 0, 8)]
def limL : List (Nat × Nat × Nat) := [(0, 344, 368), (0, 960, 968), (0, 3144, 3224)]

end

public section

theorem site_stage : (4920, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem env1_words : ((List.range 10).all fun i ↦ hasWord aL vL.S1 0 (3136 + 8 * i + 8) (.ptr 0 ((env1.getD i 0 + 8 : Nat) : Int))) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop} {D N : Nat}

/-- **The first pass's buffer is there**, for `2 ^ D` elements, at a multiple of 8, and the closure's data. -/
theorem stage_taken (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data)
    (hD : D ≤ 27) (hN : N < 2 ^ 64) (ws : Ws m0 [(936, D), (392, N)] st.data) (r13 : reg st.data .r13 = 1) (r12 : reg st.data .r12 = BitVec.ofNat 64 D) (hpc : st.pc = Host.addrOf (k + 4910)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' v, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((v, 24 * 2 ^ D) :: own) (L ++ frOf limK ++ frOf limL) st'.data → FrSame m0 recFrame frN (frOf limK ++ frOf limL) st.data.dmem st'.data.dmem →
      OwnSame own st.data.dmem st'.data.dmem → (v, 24 * 2 ^ D) ∉ own → v.toNat % 8 = 0 → Ws m0 [(336, 2 ^ D), (344, v.toNat), (352, 2 ^ D), (952, v.toNat)] st'.data → (∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env1.getD i 0)).toNat st'.data) →
      reg st'.data .r13 = 1 → reg st'.data .r14 = BitVec.ofNat 64 N → reg st'.data .r12 = BitVec.ofNat 64 D → st'.pc = Host.addrOf (k + 4949) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hpow : 2 ^ D < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos _
  have elow : BinOp.apply .and .W32 (BitVec.ofNat 64 D) (BitVec.ofNat 64 63) = BitVec.ofNat 64 D := and63_nat _ (by omega)
  have e24 : BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BinOp.apply .and .W32 (BitVec.ofNat 64 D) (BitVec.ofNat 64 63)) = BitVec.ofNat 64 (24 * 2 ^ D) := by rw [elow, shl_nat 24 (by omega)]
  have e1 : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 D) = BitVec.ofNat 64 (2 ^ D) := by rw [shl_nat 1 (by omega), Nat.one_mul]
  have wv : ∀ {m : MachineData} {o v : Nat}, v < 2 ^ 64 → FrWord m0 o v m → FrWord m0 o (BitVec.ofNat 64 v).toNat m := fun hv h ↦ by rwa [nat64 hv]
  refine C.go hM hpc hr vK (A := aK) (g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 D]) (es := []) rfl noExtra ⟨.inl rfl, trivial⟩ ⟨⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (ws.get (o := 936) (v := D) (by simp))⟩⟩, trivial⟩
    ⟨trivial, rfl, trivial⟩ ⟨fun s1 h1 _ ↦ ?_, fun s1 hh1 hr1 ↦ ?_, trivial⟩
  · have h : ((!CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 D) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 58)) && (!CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 D) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 58))) = true := h1.2.1.1
    rw [elow, ult_nat (by omega) (by decide), decide_eq_true (by omega : D < 58)] at h
    exact absurd h (by simp)
  obtain ⟨hM1, f1, o1, -, rg1, -⟩ := C.end0 hM hh1 noExtra rfl (recFrame + 8) 0 rfl (by omega) limK (by decide +kernel) (by decide)
  have R13 : reg s1.data .r13 = 1 := (rg1 .r13 rfl).trans r13
  have R15 : reg s1.data .r15 = BitVec.ofNat 64 D := (rg1 .r15 rfl).trans elow
  refine C.alloc halloc hSr site_stage hM1 hh1.2.2.1 hh1.2.2.2 hr1 (n := 24 * 2 ^ D) (by omega) ((congrArg BitVec.toNat ((rg1 .rdi rfl).trans e24)).trans (nat64 (by omega))) (rg1 .rsi rfl)
    (fun s2 σ2 hM2 hpc2 h0 sk2 hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 sk2 hpc2 h0 hal8 hno hsv2 hr2 ↦ ?_
  all_goals
    have W2 := (ws.keep f1 rfl).keep sk2.1 rfl
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 D, BitVec.ofNat 64 N]
  · refine C.go hM2 hpc2 (.refl s2) vL (A := aL) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), .inr (.inr ((hsv2 .r13 rfl).trans R13)), .inr (.inr ((hsv2 .r15 rfl).trans R15)), trivial⟩
      ⟨⟨rfl, .inl ⟨rfl, by decide, wv hN (W2.get (o := 392) (v := N) (by simp))⟩⟩, trivial⟩ ⟨trivial, trivial, trivial⟩ ⟨fun s3 h3 hr3 ↦ ?_, fun s3 h3 _ ↦ absurd ((is_eq h3.2.1.1).mp ((and_same _).trans h0)) (by decide), trivial⟩
    obtain ⟨hM3, -, -, -, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    exact C.refused hM3 h3.2.2 hr3 (A := aR 8317 8321 8) (al := 8) (by decide) vRS (g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) rfl ⟨.inl rfl, .inr (.inr ((rg3 .r14 rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 rfl)))), trivial⟩
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
  refine C.go hM2 hpc2 hr2 vL (A := aL) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), .inr (.inr ((hsv2 .r13 rfl).trans R13)), .inr (.inr ((hsv2 .r15 rfl).trans R15)), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, wv hN (W2.get (o := 392) (v := N) (by simp))⟩⟩, trivial⟩ ⟨trivial, trivial, trivial⟩ ⟨fun s3 h3 _ ↦ absurd ((and_same _).symm.trans ((is_eq h3.2.1.1).mpr rfl)) h0, fun s3 h3 hr3 ↦ ?_, trivial⟩
  have hA2 : WideAt m0 recFrame [] aL g2 := rfl
  obtain ⟨hM3, f3, o3, fw3, rg3, -⟩ := C.end0 hM2 h3 noExtra hA2 recFrame 8 rfl (by omega) limL (by decide +kernel) (by decide)
  have W3 : Ws m0 [(336, 2 ^ D), (344, (reg s2.data .rax).toNat), (352, 2 ^ D), (952, (reg s2.data .rax).toNat)] s3.data := by
    have a1 := fw3 (o := 336) (v := .bin .shl .W64 (.lit 1) (.var 19)) (by decide +kernel)
    have a2 := fw3 (o := 344) (v := .var 18) (by decide +kernel)
    have a3 := fw3 (o := 352) (v := .bin .shl .W64 (.lit 1) (.var 19)) (by decide +kernel)
    have a4 := fw3 (o := 952) (v := .var 18) (by decide +kernel)
    have e : (Sym.eval (aL.envAt k g2 s2.data) (.bin .shl .W64 (.lit 1) (.var 19))).toNat = 2 ^ D := (congrArg BitVec.toNat e1).trans (nat64 (by omega))
    rw [e] at a1 a3
    exact .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))
  have E3 : ∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env1.getD i 0)).toNat s3.data := fun i hi ↦ by
    have := fw3 (List.all_eq_true.mp env1_words i (List.mem_range.mpr hi))
    rwa [wide_ptr hA2 (env1.getD i 0)] at this
  have f13 := (f1.trans sk2.1).trans f3
  rw [List.append_nil] at f13
  exact cont s3 σ2 _ hM3 f13 ((o1.trans sk2.2).trans (o3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb)) hno hal8 W3 E3 (rg3 .r13 rfl) (rg3 .r14 rfl) ((rg3 .r12 rfl).trans ((hsv2 .r12 rfl).trans ((rg1 .r12 rfl).trans r12))) h3.2.2 hr3

end

#guard_axioms stage_taken

end

end ProverAsm.Whir.Rec.Sparse
