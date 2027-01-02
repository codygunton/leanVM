module

public import ProverAsm.Bus.X64.Products.Chunks.Facts
public import ProverAsm.Runtime.X64.WriteConf
public import Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# What the jobs' trampolines share

`gotAt_of_words`: the GOT slots of `memcpy` and `memset` at a call, from the words in them. `ChunksView.InvAt`, `ChW`: what one claim of a
`for_each_chunks_mut` job has of the job's invariant, and what it may write. `ProductsIntoW`: `products_into`'s contract under a run. `step_divW`: a division, under any run that bounds its writes.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64

@[expose] public section

/-- `ChunksView.Inv`, with the chunks of the claim `c` alone in data memory. -/
def ChunksView.InvAt (y : ChunksView) (c : Claim) (d : DataMem) : Prop :=
  (∀ w ∈ y.words, WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ y.Dst (w.1 + BitVec.ofNat 64 i)) ∧
    (∀ q, y.W c q → (d.get? q).isSome) ∧ y.dst.toNat + 24 * y.len < 2 ^ 64 ∧ 0 < y.width ∧ NoWrap y.w0 16 ∧ NoWrap y.v 24

/-- **The run `C` may write the claim's stack and its chunks.** -/
class ChW [Host] (C : WConf) (S : Nat) (y : ChunksView) (c : Claim) (m : MachineData) : Prop where
  stk : ∀ q, scratchRet m S q → C.Wr q
  out : ∀ q, y.W c q → C.Wr q

/-- `products_into`'s contract under `C`: it returns, and writes its output and its stack. -/
def ProductsIntoW [Host] (C : WConf) (rt : Runtime) (S : Nat) : Prop :=
  ∀ cur, SpecW C (Kraken.label! productsIntoLabel) (ProductsIntoPre rt S cur) (ProductsIntoPost S cur)
    fun m ↦ TaskW S [(reg m .rdx, 24 * (cur.length / 4))] m

end

public section

/-- A claim's part of the invariant. -/
theorem ChunksView.Inv.at {y : ChunksView} {d : DataMem} (h : y.Inv d) (c : Claim) : y.InvAt c d :=
  ⟨h.1, fun _ hq ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange h.2.1 (W_dst hq), h.2.2⟩

private theorem apart_of {a b : BitVec 64} {N n : Nat} (ha : a.toNat + N ≤ 2 ^ 64) (hN : 0 < N) (hn : 0 < n)
    (h : ∀ i < n, ¬ InRange a N (b + BitVec.ofNat 64 i)) : Apart b n a N := by
  unfold Apart
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · refine h 0 hn ?_
    rw [Sym.inRange_iff ha, BitVec.add_zero]
    omega
  · refine h (a.toNat - b.toNat) (by omega) ?_
    rw [Sym.inRange_iff ha, Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- **`memcpy`'s and `memset`'s GOT slots at a call** with `S` bytes of stack: each holds its function, off the stack and off the regions `areas`. -/
theorem gotAt_of_words [Kraken.Labels] {m : MachineData} {S : Nat} {areas : List (BitVec 64 × Nat)} (h1 : S ≤ (rspOf m).toNat)
    (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hw : ∀ l ∈ ["memcpy", "memset"], WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hp : ["memcpy", "memset"].Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) (hs : ∀ q, scratchRet m S q → GotApart q 1)
    (ha : ∀ x ∈ areas, NoWrap x.1 x.2 ∧ 0 < x.2 ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange x.1 x.2 (gotAddr l + BitVec.ofNat 64 i)) :
    GotAt m S areas ["memcpy", "memset"] := by
  have hstk : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨fun l hl ↦ ?_, hp⟩
  have hl' : l ∈ runtimeSyms := (show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl
  obtain ⟨hw, hnw⟩ := hw l hl
  refine ⟨fun i hi ↦ ?_, hnw, apart_of hstk (by omega) (by decide) fun i hi h ↦ hs _ h l hl' i hi (by simp [InRange]), fun x hx' ↦
    apart_of (ha x hx').1 (ha x hx').2.1 (by decide) fun i hi ↦ (ha x hx').2.2 l hl' i hi⟩
  simp only [Int.toBytes_length] at hi
  have hv := Sym.toBytes_setWidth (Kraken.Labels.label! l).toBitVec 8 i hi
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi), Option.some.injEq] at hv
  rw [hw.get? hi, hv, Sym.byteOf, Nat.pow_mul]

/-- `step_div` under `C`. -/
theorem step_divW [Host] {C : WConf} {env : Env} {S : SState} {m : MachineData} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat}
    (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m) (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0)
    {i j : Nat} (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r)) (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually C.tr (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data) ⟨m, Host.addrOf k⟩ :=
  (step_divAcc hw hk hm hrdx hb hq hrm).thenR C.lift fun _ h ↦ .done _ h

end

end ProverAsm.Bus.X64.Products
