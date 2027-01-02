module

public import ProverAsm.Bus.X64.Sort.QsB.Model
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: the partition by keys not above the pivot's

`round`: from the head (277) with `i` words done to the end of the two loops (335), `lim` words done: four words a turn (288), then one (324).
-/

namespace ProverAsm.Bus.X64.Sort.QsB.Le

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

@[expose] def rs4 : List Rg := [{ c := 4, ro := true, al := [((.reg .rcx), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 0 0 8) (.lit 32)), 0)] },
  { al := [((.bin .add .W64 (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 1 0 8))) (.reg .rbx) (.bin .add .W64 (.reg .rax) (.lit 18446744073709551608))) (.bin .mul .W64 (.reg .r15) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 0 8 8) (.lit 32)), 0)] },
  { al := [((.bin .add .W64 (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 3 0 8))) (.reg .rbx) (.bin .add .W64 (.reg .rax) (.lit 18446744073709551600))) (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .r15) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 1 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 0 16 8) (.lit 32)), 0)] },
  { al := [((.bin .add .W64 (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 5 0 8))) (.reg .rbx) (.bin .add .W64 (.reg .rax) (.lit 18446744073709551592))) (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .r15) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 1 0 8)) (.lit 1) (.lit 0))) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 0 24 8) (.lit 32)), 0)] },
  { al := [((.bin .add .W64 (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 7 0 8))) (.reg .rbx) (.bin .add .W64 (.lit 18446744073709551584) (.reg .rax))) (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .r15) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 1 0 8)) (.lit 1) (.lit 0))) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rsi) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] }]
@[expose] def rs1 : List Rg := [{ ro := true, al := [((.reg .rcx), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 0 0 8) (.lit 32)), 0)] },
  { al := [((.bin .add .W64 (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 1 0 8))) (.reg .rbx) (.bin .add .W64 (.lit 18446744073709551608) (.reg .rax))) (.bin .mul .W64 (.reg .r15) (.lit 8))), 0)] }]
@[expose] def rsH : List Rg := [{ ro := true, al := [(.bin .add .W64 (.reg .r12) (.reg .r9), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 0 0 8) (.lit 32), 0)] }]
@[expose] def rsP : List Rg := [{ ro := true, al := [(.reg .rcx, 0)] }, { al := [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r15) (.lit 8)), 0)] }]

sym_walk wH := run code jumpTargets [288, 317] 277 (S0 rsH)
sym_walk w4 := run code jumpTargets [288, 317] 288 (S0 rs4)
sym_walk wM := run code jumpTargets [324, 335] 317 (S0 rsH)
sym_walk w1 := run code jumpTargets [324, 335] 324 (S0 rs1)
sym_walk wF := run code jumpTargets [338, 346] 335 (S0 [])
sym_walk wP := run code jumpTargets [277] 338 (S0 rsP)

/-- The registers that the round leaves alone. -/
@[expose] def keep : List Reg64 := [.rsp, .rbx, .r12, .r13, .r9]

/-- What the round reads all along: `l` words from `p`, the pivot `P0` the word `j` of them. -/
structure RE (Z : Ctx) (K : BitVec 64 → BitVec 64) (L : Nat → Bool) (B0 : Abs) (P0 : BitVec 64) (p l j : Nat) : Prop where
  hN : p + l ≤ Z.N
  hNB : l ≤ Z.NB
  hj : B0.M (.v (p + j)) = P0
  jl : j < l
  hP : ∀ i < l, B0.M (.v (p + i)) ∈ Z.P
  hK : ∀ x ∈ Z.P, B0.M (.k x) = K x
  hL : ∀ i, L i = !decide ((K P0).toNat < (K (B0.M (.v (p + i)))).toNat)
  r12 : B0.r .r12 = Z.v + BitVec.ofNat 64 (8 * p)
  rbx : B0.r .rbx = Z.b
  rx : B0.r .r9 = BitVec.ofNat 64 (8 * j)

/-- **After `i` words.** -/
structure RS (Z : Ctx) (L : Nat → Bool) (B0 B : Abs) (p l lim i : Nat) : Prop extends PL L B0 B p l i where
  ptr : B.r .rcx = Z.v + BitVec.ofNat 64 (8 * (p + i))
  back : B.r .rax = Z.b + BitVec.ofNat 64 (8 * (l - i))
  cnt : B.r .r15 = BitVec.ofNat 64 (lp L i)
  rlim : B.r .rbp = BitVec.ofNat 64 lim
  regs : ∀ r ∈ keep, B.r r = B0.r r

variable [Host] {k : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {L : Nat → Bool} {B0 : Abs} {P0 : BitVec 64} {m : MachineData} {p l j lim : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
/-- **One word a turn.** -/
theorem ones (hp : Placed code k) (hY : Z.Ok) (e : RE Z K L B0 P0 p l j) (ll : lim ≤ l) (cont : ∀ B st', RS Z L B0 B p l lim lim → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 335) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = lim - i → i < lim → RS Z L B0 B p l lim i → B.r .rsi = K P0 → B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + lim)) → Rel Z B m st.data → st.pc = Host.addrOf (k + 324) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu hi h hk he hR hpc
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB
  have bx := (h.regs .rbx (by simp [keep])).trans e.rbx
  have hv : B.M (.v (p + i)) = B0.M (.v (p + i)) := h.o _ (by simp)
  have hpx := e.hP i (by omega)
  have kx : B.M (.k (B0.M (.v (p + i)))) = K (B0.M (.v (p + i))) := (h.o _ (by simp)).trans (e.hK _ hpx)
  obtain ⟨f1, f2⟩ := le_flag (K := K) (X := fun i ↦ B0.M (.v (p + i))) e.hL i
  have a1 := lp_le (L := L) i; have a2 := lp_step (L := L) i; have a3 := lp_le (L := L) (i + 1)
  have dl := dst_lt (L := L) (l := l) (i := i) (by omega)
  have s1 := cnt_le (lp L i) (lp L (i + 1)) a2.1 a2.2
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v (p + i), .k (B0.M (.v (p + i))), .b (dst L l i)]) hp w1 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs1, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]
    and_intros <;> first | exact hpx | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rs1, ApAll, ApOne, Loc.Apart]
  · simp only [rs1, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, h.ptr, h.back, h.cnt, hk, bx, hv, kx]
    rw [f2]; exact put_at' _ (t := 0) rfl (by omega) (by omega)
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      have ep : Z.v + BitVec.ofNat 64 (8 * (p + i)) + 8#64 = Z.v + BitVec.ofNat 64 (8 * (p + (i + 1))) := by adi
      have ep2 : 8#64 + (Z.v + BitVec.ofNat 64 (8 * (p + i))) = Z.v + BitVec.ofNat 64 (8 * (p + (i + 1))) := by rw [BitVec.add_comm]; exact ep
      cells [Abs.ret, h.ptr, he, ep, ep2, addr_nat hvs (show p + (i + 1) ≤ Z.N by omega), addr_nat hvs (show p + lim ≤ Z.N by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have g : RS Z L B0 C p l lim (i + 1) := by
        refine ⟨h.toPL.one (by omega) fun x ↦ by rw [← hB]; states; cells [Abs.ret, hv], ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
        · rw [← hB]; states; cells [Abs.ret, h.ptr]; first | exact ep | exact ep2
        · rw [← hB]; states; cells [Abs.ret, h.back]; adi
        · rw [← hB]; states; cells [Abs.ret, h.cnt, hv, kx, hk, f1, s1]
        · rw [← hB]; states; cells [Abs.ret, h.rlim]
        · rw [← h.regs r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    · exact ih _ (by omega) (i + 1) C st' rfl (by omega) g (by rw [← hB]; states; cells [Abs.ret, hk]) (by rw [← hB]; states; cells [Abs.ret, he]) hR2 hs2
    · obtain rfl : i + 1 = lim := by omega
      exact cont C st' g hR2 hs2

set_option maxHeartbeats 4000000 in
/-- **Four words a turn.** -/
theorem fours (hp : Placed code k) (hY : Z.Ok) (e : RE Z K L B0 P0 p l j) (ll : lim ≤ l) (cont : ∀ i B st', i ≤ lim → RS Z L B0 B p l lim i → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 317) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = lim - i → i < lim - 3 → RS Z L B0 B p l lim i → B.r .rsi = K P0 → B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + (lim - 3))) → Rel Z B m st.data → st.pc = Host.addrOf (k + 288) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu hi h hk he hR hpc
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB
  have bx := (h.regs .rbx (by simp [keep])).trans e.rbx
  have hv : ∀ t, B.M (.v (p + i + t)) = B0.M (.v (p + (i + t))) := fun t ↦ by rw [Nat.add_assoc]; exact h.o _ (by simp)
  have hv0 : B.M (.v (p + i)) = B0.M (.v (p + i)) := h.o _ (by simp)
  have hpx : ∀ t < 4, B0.M (.v (p + (i + t))) ∈ Z.P := fun t ht ↦ e.hP _ (by omega)
  have kx : ∀ t < 4, B.M (.k (B0.M (.v (p + (i + t))))) = K (B0.M (.v (p + (i + t)))) := fun t ht ↦ (h.o _ (by simp)).trans (e.hK _ (hpx t ht))
  have kx0 := kx 0 (by decide); have kx1 := kx 1 (by decide); have kx2 := kx 2 (by decide); have kx3 := kx 3 (by decide)
  rw [Nat.add_zero] at kx0
  obtain ⟨f1, g1⟩ := le_flag (K := K) (X := fun i ↦ B0.M (.v (p + i))) e.hL i
  obtain ⟨f2, g2⟩ := le_flag (K := K) (X := fun i ↦ B0.M (.v (p + i))) e.hL (i + 1)
  obtain ⟨f3, g3⟩ := le_flag (K := K) (X := fun i ↦ B0.M (.v (p + i))) e.hL (i + 2)
  obtain ⟨f4, g4⟩ := le_flag (K := K) (X := fun i ↦ B0.M (.v (p + i))) e.hL (i + 3)
  have a0 := lp_le (L := L) i; have a1 := lp_step (L := L) i; have a2 := lp_step (L := L) (i + 1); have a3 := lp_step (L := L) (i + 2); have a4 := lp_step (L := L) (i + 3)
  have b1 := lp_le (L := L) (i + 1); have b2 := lp_le (L := L) (i + 2); have b3 := lp_le (L := L) (i + 3); have b4 := lp_le (L := L) (i + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at f2 f3 f4 a2 a3 a4
  have s1 := cnt_le (lp L i) (lp L (i + 1)) a1.1 a1.2; have s2 := cnt_le (lp L (i + 1)) (lp L (i + 2)) a2.1 a2.2; have s3 := cnt_le (lp L (i + 2)) (lp L (i + 3)) a3.1 a3.2; have s4 := cnt_le (lp L (i + 3)) (lp L (i + 4)) a4.1 a4.2
  have d0 := dst_lt (L := L) (l := l) (i := i) (by omega); have d1 := dst_lt (L := L) (l := l) (i := i + 1) (by omega); have d2 := dst_lt (L := L) (l := l) (i := i + 2) (by omega); have d3 := dst_lt (L := L) (l := l) (i := i + 3) (by omega)
  have n01 := dst_ne (L := L) (l := l) (t := i) (i := i + 1) (by omega) (by omega); have n02 := dst_ne (L := L) (l := l) (t := i) (i := i + 2) (by omega) (by omega); have n03 := dst_ne (L := L) (l := l) (t := i) (i := i + 3) (by omega) (by omega)
  have n12 := dst_ne (L := L) (l := l) (t := i + 1) (i := i + 2) (by omega) (by omega); have n13 := dst_ne (L := L) (l := l) (t := i + 1) (i := i + 3) (by omega) (by omega); have n23 := dst_ne (L := L) (l := l) (t := i + 2) (i := i + 3) (by omega) (by omega)
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v (p + i), .k (B0.M (.v (p + i))), .b (dst L l i), .k (B0.M (.v (p + (i + 1)))), .b (dst L l (i + 1)), .k (B0.M (.v (p + (i + 2)))), .b (dst L l (i + 2)), .k (B0.M (.v (p + (i + 3)))), .b (dst L l (i + 3))]) hp w4 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs4, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]
    and_intros <;> first | exact hpx 0 (by decide) | exact hpx 1 (by decide) | exact hpx 2 (by decide) | exact hpx 3 (by decide) | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rs4, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rs4, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, h.ptr, h.back, h.cnt, hk, bx, hv, hv0, kx0, kx1, kx2, kx3, f1, f2, f3, s1, s2, s3, sub_24, sub_32, sub_32']
    · rw [g1]; exact put_at' _ (t := 0) (by omega) (by omega) (by omega)
    · rw [g2]; exact put_at' _ (t := 1) (by omega) (by omega) (by omega)
    · rw [g3]; exact put_at' _ (t := 2) (by omega) (by omega) (by omega)
    · rw [g4]; exact put_at' _ (t := 3) (by omega) (by omega) (by omega)
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      have ep : Z.v + BitVec.ofNat 64 (8 * (p + i)) + 32#64 = Z.v + BitVec.ofNat 64 (8 * (p + (i + 4))) := by adi
      have ep2 : 32#64 + (Z.v + BitVec.ofNat 64 (8 * (p + i))) = Z.v + BitVec.ofNat 64 (8 * (p + (i + 4))) := by rw [BitVec.add_comm]; exact ep
      cells [Abs.ret, h.ptr, he, ep, ep2, addr_nat hvs (show p + (i + 4) ≤ Z.N by omega), addr_nat hvs (show p + (lim - 3) ≤ Z.N by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have g : RS Z L B0 C p l lim (i + 4) := by
        refine ⟨h.toPL.four (by omega) fun x ↦ by rw [← hB]; states; cells [Abs.ret, hv, hv0], ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
        · rw [← hB]; states; cells [Abs.ret, h.ptr]; first | exact ep | exact ep2
        · rw [← hB]; states; cells [Abs.ret, h.back, sub_24, sub_32, sub_32']; adi
        · rw [← hB]; states; cells [Abs.ret, h.cnt, hv, hv0, kx0, kx1, kx2, kx3, hk, f1, f2, f3, f4, s1, s2, s3, s4, sub_24, sub_32, sub_32']
        · rw [← hB]; states; cells [Abs.ret, h.rlim]
        · rw [← h.regs r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    · exact ih _ (by omega) (i + 4) C st' rfl (by omega) g (by rw [← hB]; states; cells [Abs.ret, hk]) (by rw [← hB]; states; cells [Abs.ret, he]) hR2 hs2
    · exact cont (i + 4) C st' (by omega) g hR2 hs2

omit [Host] in
theorem lim3 {n : Nat} (hn : n < 2 ^ 64) : (if n % 2 ^ 64 < 3 % 2 ^ 64 then 0#64 else BitVec.ofNat 64 n - 3#64) = BitVec.ofNat 64 (n - 3) := by
  rw [Nat.mod_eq_of_lt hn]; split
  · rw [show n - 3 = 0 by omega]
  · rw [oN, oN, oN, oI_sub]; congr 1; omega

set_option maxHeartbeats 2000000 in
/-- **The round**: from `i` to `lim` words. -/
theorem round (hp : Placed code k) (hY : Z.Ok) (e : RE Z K L B0 P0 p l j) (hP0 : P0 ∈ Z.P) (l64 : l < 2 ^ 32) (ll : lim ≤ l) {i : Nat} (hi : i ≤ lim) {B : Abs} (h : RS Z L B0 B p l lim i) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 277))
    (cont : ∀ B st', RS Z L B0 B p l lim lim → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 335) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs; have hN := e.hN; have jl := e.jl
  have hx : ∀ B, RS Z L B0 B p l lim i → True := fun _ _ ↦ trivial
  -- the regions of the two heads
  have al : ∀ (i : Nat) (B : Abs), RS Z L B0 B p l lim i → ∀ a, AlAll Z (B.ret a) [.v (p + j), .k P0] [.v (p + j), .k P0] rsH := by
    intro i B h a
    have hx := (h.regs .r9 (by simp [keep])).trans e.rx
    have e12 := (h.regs .r12 (by simp [keep])).trans e.r12
    have hv0 : B.M (.v (p + j)) = P0 := by rw [h.o _ (by simp)]; exact e.hj
    simp only [rsH, AlAll, AlOne, and_true]; cells [Abs.ret, oi_zero, Ctx.addr, e12, hx, hv0, and_true]; adr
  have ok : OkAll Z [.v (p + j), .k P0] rsH := by exact ⟨⟨rfl, by decide, .inl rfl⟩, (show p + j + 1 ≤ Z.N by omega), ⟨rfl, by decide, .inl rfl⟩, ⟨rfl, hP0⟩, trivial⟩
  have kp : ∀ (i : Nat) (B : Abs), RS Z L B0 B p l lim i → B.M (.k P0) = K P0 := fun i B h ↦ (h.o _ (by simp)).trans (e.hK _ hP0)
  have vp : ∀ (i : Nat) (B : Abs), RS Z L B0 B p l lim i → B.M (.v (p + j)) = P0 := fun i B h ↦ (h.o _ (by simp)).trans e.hj
  have e12 : ∀ (i : Nat) (B : Abs), RS Z L B0 B p l lim i → B.r .r12 = Z.v + BitVec.ofNat 64 (8 * p) := fun i B h ↦ (h.regs .r12 (by simp [keep])).trans e.r12
  have l3 := lim3 (n := lim) (by omega)
  have ea : Z.v + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (lim - 3) * 8#64 = Z.v + BitVec.ofNat 64 (8 * (p + (lim - 3))) := by adi
  have eb : Z.v + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 lim * 8#64 = Z.v + BitVec.ofNat 64 (8 * (p + lim)) := by adi
  -- the second loop
  have sec : ∀ i B st, i ≤ lim → RS Z L B0 B p l lim i → Rel Z B m st.data → st.pc = Host.addrOf (k + 317) → Eventually (step1 Host.exe) Q st := by
    intro i B st hi h hR hpc
    refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v (p + j), .k P0]) hp wM (by decide +kernel) hY rfl (hR.ret _) hpc ok (by simp [rsH, ApAll, ApOne]) (al i B h _) ?_
    refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h.ptr, h.rlim, e12 i B h, eb, addr_nat hvs (show p + i ≤ Z.N by omega), addr_nat hvs (show p + lim ≤ Z.N by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have g : RS Z L B0 C p l lim i := by
        have cM : ∀ x, C.M x = B.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]
        refine ⟨⟨fun t ht ↦ (cM _).trans (h.pt t ht), fun x hx ↦ (cM _).trans (h.o x hx)⟩, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
        · rw [← hB]; states; cells [Abs.ret, h.ptr]
        · rw [← hB]; states; cells [Abs.ret, h.back]
        · rw [← hB]; states; cells [Abs.ret, h.cnt]
        · rw [← hB]; states; cells [Abs.ret, h.rlim]
        · rw [← h.regs r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    · obtain rfl : i = lim := by omega
      exact cont C st' g hR2 hs2
    · refine ones hp hY e ll cont _ i C st' rfl (by omega) g ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, oi_zero, kp i B h, vp i B h, h.rlim, e12 i B h, eb]
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v (p + j), .k P0]) hp wH (by decide +kernel) hY rfl (hR.ret _) hpc ok (by simp [rsH, ApAll, ApOne]) (al i B h _) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h.ptr, h.rlim, BitVec.toNat_ofNat, l3, e12 i B h, ea, addr_nat hvs (show p + i ≤ Z.N by omega), addr_nat hvs (show p + (lim - 3) ≤ Z.N by omega)] at hc2
    generalize hB : Cells.next _ _ _ = C at hR2
    have g : RS Z L B0 C p l lim i := by
      have cM : ∀ x, C.M x = B.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]
      refine ⟨⟨fun t ht ↦ (cM _).trans (h.pt t ht), fun x hx ↦ (cM _).trans (h.o x hx)⟩, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
      · rw [← hB]; states; cells [Abs.ret, h.ptr]
      · rw [← hB]; states; cells [Abs.ret, h.back]
      · rw [← hB]; states; cells [Abs.ret, h.cnt]
      · rw [← hB]; states; cells [Abs.ret, h.rlim]
      · rw [← h.regs r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
  · exact sec i C st' hi g hR2 hs2
  · refine fours hp hY e ll (fun i' B' st' h1 h2 h3 h4 ↦ sec i' B' st' h1 h2 h3 h4) _ i C st' rfl (by omega) g ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, oi_zero, kp i B h, vp i B h, h.rlim, e12 i B h, BitVec.toNat_ofNat, l3, ea]

set_option maxHeartbeats 2000000 in
/-- **The partition**: all `l` words, the pivot between the two rounds. -/
theorem part (hp : Placed code k) (hY : Z.Ok) (e : RE Z K L B0 P0 p l j) (hP0 : P0 ∈ Z.P) (l64 : l < 2 ^ 32) (h13 : B0.r .r13 = BitVec.ofNat 64 l) {B : Abs} (h : RS Z L B0 B p l j 0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 277))
    (cont : ∀ B st', RS Z L B0 B p l l l → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 346) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs; have hN := e.hN; have jl := e.jl; have hNB := e.hNB
  refine round hp hY e hP0 l64 (Nat.le_of_lt jl) (Nat.zero_le j) h hR hpc fun C st1 g hR1 hpc1 ↦ ?_
  have c13 := (g.regs .r13 (by simp [keep])).trans h13
  refine go (ri := 0) (A := C.ret (k + 0)) (ls := []) hp wF (by decide +kernel) hY rfl (hR1.ret _) hpc1 trivial trivial trivial ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st2 hR2 hc2 hs2
    cells [Abs.ret, g.rlim, c13] at hc2
    rw [ofN_inj (by omega) (by omega)] at hc2
  · omega
  · generalize hB : Cells.next _ _ _ = D at hR2
    have dM : ∀ x, D.M x = C.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]
    have g2 : RS Z L B0 D p l j j := by
      refine ⟨⟨fun t ht ↦ (dM _).trans (g.pt t ht), fun x hx ↦ (dM _).trans (g.o x hx)⟩, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
      · rw [← hB]; states; cells [Abs.ret, g.ptr]
      · rw [← hB]; states; cells [Abs.ret, g.back]
      · rw [← hB]; states; cells [Abs.ret, g.cnt]
      · rw [← hB]; states; cells [Abs.ret, g.rlim]
      · rw [← g.regs r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    have d13 := (g2.regs .r13 (by simp [keep])).trans h13
    have dbx := (g2.regs .rbx (by simp [keep])).trans e.rbx
    have a1 := lp_le (L := L) j
    have Lj : L j = true := by rw [e.hL, e.hj]; simp
    have ed : dst L l j = lp L j := by unfold dst; rw [Lj]; rfl
    have es : lp L (j + 1) = lp L j + 1 := by rw [lp_succ, Lj]; rfl
    refine go (ri := 0) (A := D.ret (k + 0)) (ls := [.v (p + j), .b (dst L l j)]) hp wP (by decide +kernel) hY rfl (hR2.ret _) hs2 ?_ ?_ ?_ ?_
    · have := dst_lt (L := L) jl
      simp only [rsP, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
    · simp [rsP, ApAll, ApOne, Loc.Apart]
    · simp only [rsP, AlAll, AlOne, and_true]; cells [Abs.ret, oi_zero, Ctx.addr, g2.ptr, g2.back, g2.cnt, dbx, ed, true_and]; adi
    · refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
      generalize hG : Cells.next _ _ _ = G at hR3
      have hv : D.M (.v (p + j)) = B0.M (.v (p + j)) := g2.o _ (by simp)
      have g3 : RS Z L B0 G p l l (j + 1) := by
        refine ⟨g2.toPL.one jl fun x ↦ by rw [← hG]; states; cells [Abs.ret, hv], ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
        · rw [← hG]; states; cells [Abs.ret, g2.ptr]; first | adi | (rw [BitVec.add_comm 8#64]; adi)
        · rw [← hG]; states; cells [Abs.ret, g2.back]; adi
        · rw [es, ← hG]; states; cells [Abs.ret, g2.cnt]; exact (BitVec.ofNat_add _ _).symm
        · rw [← hG]; states; cells [Abs.ret, d13]
        · rw [← g2.regs r hr, ← hG]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      refine round hp hY e hP0 l64 (Nat.le_refl l) (by omega) g3 hR3 hs3 fun U st4 u hR4 hpc4 ↦ ?_
      have u13 := (u.regs .r13 (by simp [keep])).trans h13
      refine go (ri := 0) (A := U.ret (k + 0)) (ls := []) hp wF (by decide +kernel) hY rfl (hR4.ret _) hpc4 trivial trivial trivial ?_
      refine ⟨?_, ?_, trivial⟩
      all_goals
        intro st5 hR5 hc5 hs5
        cells [Abs.ret, u.rlim, u13] at hc5
      · generalize hW : Cells.next _ _ _ = W at hR5
        have wM : ∀ x, W.M x = U.M x := fun x ↦ by rw [← hW]; states; cells [Abs.ret]
        refine cont W st5 ⟨⟨fun t ht ↦ (wM _).trans (u.pt t ht), fun x hx ↦ (wM _).trans (u.o x hx)⟩, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩ hR5 hs5
        · rw [← hW]; states; cells [Abs.ret, u.ptr]
        · rw [← hW]; states; cells [Abs.ret, u.back]
        · rw [← hW]; states; cells [Abs.ret, u.cnt]
        · rw [← hW]; states; cells [Abs.ret, u.rlim]
        · rw [← u.regs r hr, ← hW]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      · exact absurd trivial hc5

end

#guard_axioms part

end ProverAsm.Bus.X64.Sort.QsB.Le
