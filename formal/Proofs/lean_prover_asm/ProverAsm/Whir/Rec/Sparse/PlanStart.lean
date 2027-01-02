module

public import ProverAsm.Whir.Rec.Sparse.Steps
public import ProverAsm.Whir.Rec.Sparse.Walks5
import all ProverAsm.Whir.Rec.Sparse.Walks5
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Commit.X64.Keep.Window
import ProverAsm.Heavy

/-!
# The sparse arm's plan starts (x86-64)

`plan_start`: from directive 5491 to 5531, the head of the replicas' loop, with the replica `0`. `planNums`: the numbers that the loops use. The `Vec` of the plan at `256(%rsp)` is empty, that of the ends at `136(%rsp)` has the one end `0`.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (sub_nat)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The numbers of the plan's loops**: `n` evaluations at `ev`, the byte tables at `tb`, the domain's logarithm `D`, and that of a window. -/
def planNums (D n : Nat) (ev tb : BitVec 64) : List (Nat × Nat) := [(856, n), (2472, tb.toNat), (2480, ev.toNat), (248, D), (1904, 10)]

def limR : List (Nat × Nat × Nat) := [(0, 144, 168), (0, 256, 288), (0, 864, 880), (0, 1912, 1920), (0, 2432, 2456), (0, 2472, 2504)]

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb0 cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop} {D n : Nat} {ev tb e : BitVec 64}

/-- **The plan's loops start.** -/
theorem plan_start (C : Cx k rt S σ T pool wp tb0 cell sc blocks ps m0) (hM : Mid rt S σ T pool wp tb0 cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (hD : 10 ≤ D ∧ D ≤ 27) (hn : n < 2 ^ 64)
    (ws : Ws m0 [(1208, D), (200, D - 10), (1176, ev.toNat), (1184, n), (1200, tb.toNat), (1912, 10)] st.data) (rbx : reg st.data .rbx = e) (r12 : reg st.data .r12 = BitVec.ofNat 64 D) (hpc : st.pc = Host.addrOf (k + 5491)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb0 cell sc blocks ps m0 d1 own1 recFrame σ' lines own (L ++ frOf limR) st'.data → FrSame m0 recFrame frN (frOf limR) st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      Ws m0 (planNums D n ev tb ++ [(256, 0), (264, 8), (272, 0), (136, 1), (144, e.toNat), (152, 1), (864, 0)]) st'.data → st'.pc = Host.addrOf (k + 5531) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have wv : ∀ {m : MachineData} {o v : Nat}, v < 2 ^ 64 → FrWord m0 o v m → FrWord m0 o (BitVec.ofNat 64 v).toNat m := fun hv h ↦ by rwa [nat64 hv]
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [e, BitVec.ofNat 64 D, BitVec.ofNat 64 (D - 10), ev, BitVec.ofNat 64 n, tb]
  refine C.go hM hpc hr yA (A := pA) (g := g) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rbx), .inr (.inr r12), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (ws.get (o := 1208) (v := D) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (ws.get (o := 200) (v := D - 10) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws.get (o := 1176) (v := ev.toNat) (by simp)⟩⟩,
      ⟨rfl, .inl ⟨rfl, by decide, wv hn (ws.get (o := 1184) (v := n) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws.get (o := 1200) (v := tb.toNat) (by simp)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws.get (o := 1912) (v := 10) (by simp)⟩⟩, trivial⟩
    ⟨trivial, trivial⟩ ⟨fun s1 h1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, f1, o1, fw, -, -⟩ := C.end0 hM h1 noExtra rfl recFrame 8 rfl (by omega) limR (by decide +kernel) (by decide)
  have num : ∀ {o x : Nat} {v : Sym}, hasWord pA yA.S0 0 (o + 8) v = true → v.eval (pA.envAt k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x s1.data := fun h e hx ↦ by
    have := fw h
    rwa [e, nat64 hx] at this
  have e10 : BinOp.apply .sub .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 (D - 10)) = BitVec.ofNat 64 10 := by rw [sub_nat (by omega) (by omega)]; congr 1; omega
  refine cont s1 hM1 f1 o1 ?_ h1.2.2 hr1
  exact .cons (num (v := .var 22) (by decide +kernel) rfl hn) <| .cons (fw (o := 2472) (v := .var 23) (by decide +kernel)) <| .cons (fw (o := 2480) (v := .var 21) (by decide +kernel)) <| .cons (num (v := .var 19) (by decide +kernel) rfl (by omega)) <|
    .cons (num (v := .bin .sub .W64 (.var 19) (.var 20)) (by decide +kernel) e10 (by decide)) <| .cons (num (v := .lit 0) (by decide +kernel) rfl (by decide)) <| .cons (num (v := .lit 8) (by decide +kernel) rfl (by decide)) <|
    .cons (num (v := .lit 0) (by decide +kernel) rfl (by decide)) <| .cons (num (v := .lit 1) (by decide +kernel) rfl (by decide)) <| .cons (fw (o := 144) (v := .var 18) (by decide +kernel)) <| .cons (num (v := .lit 1) (by decide +kernel) rfl (by decide)) <|
    .cons (num (v := .lit 0) (by decide +kernel) rfl (by decide)) .nil

end

#guard_axioms plan_start

end

end ProverAsm.Whir.Rec.Sparse
