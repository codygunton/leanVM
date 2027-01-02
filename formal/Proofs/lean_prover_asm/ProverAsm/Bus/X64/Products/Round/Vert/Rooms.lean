module

public import ProverAsm.Bus.X64.Products.Round.Vert.Room
import ProverAsm.Heavy

/-!
# The vertical fold: the three buffers for the folded groups

`rooms_run`: from the first tree's spare buffer (6325) to the list of the tasks (7429): `room_tree` for each tree.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the work on the three buffers writes. -/
def wrR : List (Nat × Nat) := [(48, 56), (96, 104), (128, 136), (672, 680), (1416, 1440), (1856, 1880), (1960, 1984), (2064, 2088)]

/-- **The words of the spare buffer** `q` of the tree `t`, with room for `n` groups. -/
structure SpareWords (m0 : MachineData) (q : Buf) (n t : Nat) (m : MachineData) : Prop where
  cap : FW m0 m (1808 + 104 * t + 48) q.cap
  ptr : FW m0 m (1808 + 104 * t + 56) q.ptr.toNat
  len : FW m0 m (1808 + 104 * t + 64) n

end

public section

theorem SpareWords.keep {m0 m m' : MachineData} {q : Buf} {n t : Nat} (h : SpareWords m0 q n t m) {L : List (Nat × Nat)} (hf : FrSame m0 L m.dmem m'.dmem) (ht : t < 3) (hc : clear L (1808 + 104 * t + 48) 24 = true) : SpareWords m0 q n t m' := by
  have sub : ∀ o < 24, o + 8 ≤ 24 → clear L (1808 + 104 * t + 48 + o) = true := fun o _ h2 ↦ by
    refine List.all_eq_true.mpr fun r hr ↦ ?_
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega
  exact ⟨hf.word (sub 0 (by decide) (by decide)) (by omega) h.cap, hf.word (sub 8 (by decide) (by decide)) (by omega) h.ptr, hf.word (sub 16 (by decide) (by decide)) (by omega) h.len⟩

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {n : Nat → Nat} {dst : Nat → BitVec 64}

/-- **The three buffers** (6325 to 7429). `b` are the spare buffers as they are, `q` those with room for the folded groups. -/
theorem rooms_run (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) {b : Nat → Buf} (P : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((b 0).block 1536 ++ ((b 1).block 1536 ++ ((b 2).block 1536 ++ own))) σ' st.data)
    (hpc : st.pc = Host.addrOf (k + 6325)) (N : Nums st.data n dst 0) (hh : ∀ t < 3, ∀ x ∈ (b t).block 1536, x ∉ hold) (hb : ∀ t < 3, 1536 * (b t).cap < 2 ^ 63 ∧ (b t).ptr ≠ 0 ∧ (b t).ptr.toNat % 64 = 0)
    (w1 : ∀ t < 3, FW m0 st.data (1808 + 104 * t + 48) (b t).cap) (w2 : ∀ t < 3, FW m0 st.data (1808 + 104 * t + 56) (b t).ptr.toNat) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' (q : Nat → Buf), st'.pc = Host.addrOf (k + 7429) →
      Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((q 0).block 1536 ++ ((q 1).block 1536 ++ ((q 2).block 1536 ++ own))) σ'' st'.data → (∀ t < 3, Roomy (q t) (n t)) →
      Nums st'.data n (fun u ↦ (q u).ptr) 3 → (∀ t < 3, SpareWords m0 (q t) (n t) t st'.data) → FW m0 st'.data 1416 (n 0) → FW m0 st'.data 1424 (n 1) → FW m0 st'.data 1432 (n 2) → FrSame m0 wrR st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine room_tree H hp hfree hpm hSr (t := 0) (by decide) hn P hpc N (hh 0 (by decide)) (hb 0 (by decide)) (w1 0 (by decide)) (w2 0 (by decide)) hs stop fun st1 σ1 q0 p1 P1 R1 N1 a1 a2 a3 a4 f1 s1 ↦ ?_
  obtain ⟨n1, n2, n3⟩ := a4 rfl
  have W0 : SpareWords m0 q0 (n 0) 0 st1.data := ⟨a1, a2, a3⟩
  have e1 : ((b 1).block 1536 ++ (q0.block 1536 ++ ((b 2).block 1536 ++ own))).Perm (q0.block 1536 ++ ((b 1).block 1536 ++ ((b 2).block 1536 ++ own))) := by
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  refine room_tree H hp hfree hpm hSr (t := 1) (by decide) hn (P1.perm e1) p1 N1 (hh 1 (by decide)) (hb 1 (by decide)) (f1.word (by decide) (by decide) (w1 1 (by decide))) (f1.word (by decide) (by decide) (w2 1 (by decide))) s1 stop
    fun st2 σ2 q1 p2 P2 R2 N2 b1 b2 b3 _ f2 s2 ↦ ?_
  have W1 : SpareWords m0 q1 (n 1) 1 st2.data := ⟨b1, b2, b3⟩
  have e2 : ((b 2).block 1536 ++ (q0.block 1536 ++ (q1.block 1536 ++ own))).Perm (q1.block 1536 ++ (q0.block 1536 ++ ((b 2).block 1536 ++ own))) := by
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  have f12 : FrSame m0 wrR st.data.dmem st2.data.dmem := (f1.mono (by decide)).into f2 (by decide)
  refine room_tree H hp hfree hpm hSr (t := 2) (by decide) hn (P2.perm e2) p2 N2 (hh 2 (by decide)) (hb 2 (by decide)) (f2.word (by decide) (by decide) (f1.word (by decide) (by decide) (w1 2 (by decide))))
    (f2.word (by decide) (by decide) (f1.word (by decide) (by decide) (w2 2 (by decide)))) s2 stop fun st3 σ3 q2 p3 P3 R3 N3 c1 c2 c3 _ f3 s3 ↦ ?_
  let q : Nat → Buf := fun u ↦ if u = 0 then q0 else if u = 1 then q1 else q2
  have e3 : (q0.block 1536 ++ (q1.block 1536 ++ (q2.block 1536 ++ own))).Perm (q2.block 1536 ++ (q0.block 1536 ++ (q1.block 1536 ++ own))) := by
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  have three : ∀ {p : Nat → Prop}, p 0 → p 1 → p 2 → ∀ t < 3, p t := fun {p} h0 h1 h2 t ht ↦ by
    match t, ht with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
  have keep : ∀ {o v : Nat}, clear (wrB 1) o = true → clear (wrB 2) o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st3.data o v := fun h1 h2 h3 h ↦ f3.word h2 h3 (f2.word h1 h3 h)
  exact cont st3 σ3 q p3 (P3.perm e3) (three R1 R2 R3) ⟨N3.r14, N3.r13, N3.rbx, N3.rsi, three (N3.dst 0 (by decide)) (N3.dst 1 (by decide)) (N3.dst 2 (by decide))⟩
    (three ((W0.keep f2 (by decide) (by decide)).keep f3 (by decide) (by decide)) (W1.keep f3 (by decide) (by decide)) ⟨c1, c2, c3⟩) (keep (by decide) (by decide) (by decide) n1) (keep (by decide) (by decide) (by decide) n2)
    (keep (by decide) (by decide) (by decide) n3) (f12.into f3 (by decide)) s3

end

#guard_axioms rooms_run

end ProverAsm.Bus.X64.Products.Vert
