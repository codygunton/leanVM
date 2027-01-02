module

public import ProverAsm.Bus.X64.Sort.QsB.Copy
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: the right part comes back after the partition by keys below the pivot's

From 179 to 251: the `r` words at the end of the scratch go to the slice from word `q` on, the last one first: 16 words a turn (202), 4 (229), 1 (244).
-/

namespace ProverAsm.Bus.X64.Sort.QsB.BackLess

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

@[expose] def rs16 : List Rg := [{ c := 16, ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r8) (.lit 8))), 96), ((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r8) (.lit 8))) (.lit 18446744073709551584)), 64), ((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r8) (.lit 8))) (.lit 18446744073709551552)), 32), ((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r8) (.lit 8))) (.lit 18446744073709551520)), 0)] }, { c := 16, al := [((.reg .rdx), 96), ((.bin .add .W64 (.reg .rdx) (.lit 18446744073709551520)), 0), ((.bin .add .W64 (.reg .rdx) (.lit 18446744073709551552)), 32), ((.bin .add .W64 (.reg .rdx) (.lit 18446744073709551584)), 64)] }]
@[expose] def rs4 : List Rg := [{ c := 4, ro := true, al := [((.reg .rdi), 0)] }, { c := 4, al := [((.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rcx) (.lit 8))), 0)] }]
@[expose] def rs1 : List Rg := [{ ro := true, al := [((.reg .rdx), 0)] }, { al := [((.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rcx) (.lit 8))), 0)] }]
@[expose] def rsS : List Rg := []

sym_walk wS := run code jumpTargets [202, 229, 244, 251, 689] 179 (S0 rsS)
sym_walk w16 := run code jumpTargets [202, 229, 244, 251] 202 (S0 rs16)
sym_walk w4 := run code jumpTargets [229, 244, 251] 229 (S0 rs4)
sym_walk w1 := run code jumpTargets [244, 251] 244 (S0 rs1)

/-- The registers that the copy leaves alone. -/
@[expose] def keep : List Reg64 := [.rsp, .rbx, .r12, .r13, .r14, .rbp, .rsi]
@[expose] def keep0 : List Reg64 := [.rsp, .rbx, .r12, .r13, .r14, .rbp]

/-- What the copy reads all along: `a` words of the left part from `p`, `r` of the right one after them. -/
structure CE (Z : Ctx) (B0 : Abs) (p a r : Nat) : Prop where
  hN : p + a + r ≤ Z.N
  hNB : a + r ≤ Z.NB
  hl : a + r ≤ 256
  rbx : B0.r .rbx = Z.b
  r12 : B0.r .r12 = Z.v + BitVec.ofNat 64 (8 * p)
  r13 : B0.r .r13 = BitVec.ofNat 64 (a + r)
  cnt : B0.r .r14 = BitVec.ofNat 64 a

variable [Host] {k : Nat} {Z : Ctx} {B0 : Abs} {m : MachineData} {p a r : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
/-- **One word a turn.** -/
theorem ones (hp : Placed code k) (hY : Z.Ok) (e : CE Z B0 p a r) (cont : ∀ B st', Bk B0 B (p + a) (a + r) r r → (∀ x ∈ keep, B.r x = B0.r x) → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = r - i → i < r → Bk B0 B (p + a) (a + r) r i → (∀ x ∈ keep, B.r x = B0.r x) → B.r .rcx = BitVec.ofNat 64 (a + i) → B.r .rdx = Z.b + BitVec.ofNat 64 (8 * (a + r - 1 - i)) → Rel Z B m st.data → st.pc = Host.addrOf (k + 244) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu hi h hk h1 h2 hR hpc
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB; have hl := e.hl
  have b12 := (hk .r12 (by simp [keep])).trans e.r12
  have b13 := (hk .r13 (by simp [keep])).trans e.r13
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.b (a + r - 1 - i), .v (p + a + i)]) hp w1 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs1, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
  · simp [rs1, ApAll, ApOne, Loc.Apart]
  · simp only [rs1, AlAll, AlOne, and_true]; cells [Abs.ret, oi_zero, Ctx.addr, h1, h2, b12, true_and]; adi
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h1, b13] at hc2
      rw [show BitVec.ofNat 64 (a + i) + 1#64 = BitVec.ofNat 64 (a + i + 1) from (BitVec.ofNat_add _ 1).symm, ofN_inj (by omega) (by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have ck : ∀ x ∈ keep, C.r x = B0.r x := fun r hr ↦ by rw [← hk r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have g : Bk B0 C (p + a) (a + r) r (i + 1) := h.one hi fun x ↦ by rw [← hB]; states; cells [Abs.ret]
    · exact ih _ (by omega) (i + 1) C st' rfl (by omega) g ck (by rw [← hB]; states; cells [Abs.ret, h1]; rw [← BitVec.ofNat_add]; rfl) (by rw [← hB]; states; cells [Abs.ret, h2]; adi) hR2 hs2
    · have ei : i + 1 = r := by omega
      exact cont C st' (ei ▸ g) ck hR2 hs2

set_option maxHeartbeats 2000000 in
/-- **Four words a turn.** -/
theorem fours (hp : Placed code k) (hY : Z.Ok) (e : CE Z B0 p a r) (cont : ∀ B st', Bk B0 B (p + a) (a + r) r r → (∀ x ∈ keep, B.r x = B0.r x) → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = r - i → i % 4 = 0 → i + 4 ≤ r → Bk B0 B (p + a) (a + r) r i → (∀ x ∈ keep, B.r x = B0.r x) → B.r .rcx = BitVec.ofNat 64 i → B.r .rax = BitVec.ofNat 64 (4 * (r / 4)) → B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + a)) → B.r .rsi = BitVec.ofNat 64 r →
      B.r .rdi = Z.b + BitVec.ofNat 64 (8 * (a + r - 4 - i)) → Rel Z B m st.data → st.pc = Host.addrOf (k + 229) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu i4 hi h hk h1 h2 h3 h4 h5 hR hpc
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB; have hl := e.hl
  have bcnt := (hk .r14 (by simp [keep])).trans e.cnt
  have bbx := (hk .rbx (by simp [keep])).trans e.rbx
  have b13 := (hk .r13 (by simp [keep])).trans e.r13
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.b (a + r - 4 - i), .v (p + a + i)]) hp w4 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs4, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true]; omega
  · simp [rs4, ApAll, ApOne, Loc.Apart]
  · simp only [rs4, AlAll, AlOne, and_true]; cells [Abs.ret, oi_zero, Ctx.addr, h1, h3, h5, true_and]; adi
  · refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h1, h2, h4] at hc2
      have e4 : 4#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 4) := by rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ 4).symm
      rw [e4] at hc2
      simp only [ofN_inj (show 4 * (r / 4) < 2 ^ 64 by omega) (show i + 4 < 2 ^ 64 by omega), ofN_inj (show r < 2 ^ 64 by omega) (show 4 * (r / 4) < 2 ^ 64 by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have ck : ∀ x ∈ keep, C.r x = B0.r x := fun r hr ↦ by rw [← hk r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have g : Bk B0 C (p + a) (a + r) r (i + 4) := h.four hi (by omega) fun x ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul]
    · exact ih _ (by omega) (i + 4) C st' rfl (by omega) (by omega) g ck (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) hR2 hs2
    · have ei : i + 4 = r := by omega
      exact cont C st' (ei ▸ g) ck hR2 hs2
    · refine ones hp hY e cont _ (i + 4) C st' rfl (by omega) g ck ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, bcnt, bbx, b13, shl3]; rw [hc2.2]
      · rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
      · adi

set_option maxHeartbeats 4000000 in
/-- **Sixteen words a turn.** -/
theorem sixteens (hp : Placed code k) (hY : Z.Ok) (e : CE Z B0 p a r) (cont : ∀ B st', Bk B0 B (p + a) (a + r) r r → (∀ x ∈ keep, B.r x = B0.r x) → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = r - i → i % 16 = 0 → i + 16 ≤ r → Bk B0 B (p + a) (a + r) r i → (∀ x ∈ keep, B.r x = B0.r x) → B.r .r8 = BitVec.ofInt 64 (-(i : Int)) → B.r .rax = BitVec.ofNat 64 (16 * (r / 16)) → B.r .rcx = BitVec.ofInt 64 (-((16 * (r / 16) : Nat) : Int)) → B.r .rsi = BitVec.ofNat 64 r →
      B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + a + i)) + 96#64 → B.r .rdi = Z.b + BitVec.ofNat 64 (8 * (a + r)) - 32#64 → Rel Z B m st.data → st.pc = Host.addrOf (k + 202) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu i16 hi h hk h1 h2 h3 h4 h5 h6 hR hpc
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB; have hl := e.hl
  have bcnt := (hk .r14 (by simp [keep])).trans e.cnt
  have bbx := (hk .rbx (by simp [keep])).trans e.rbx
  have b12 := (hk .r12 (by simp [keep])).trans e.r12
  have b13 := (hk .r13 (by simp [keep])).trans e.r13
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.b (a + r - 16 - i), .v (p + a + i)]) hp w16 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs16, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true]; omega
  · simp [rs16, ApAll, ApOne, Loc.Apart]
  · simp only [rs16, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, h1, h5, h6, sub_32, sub_64, sub_96]
    all_goals adi
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      have t4 : BitVec.ofNat 64 r &&& 18446744073709551612#64 = BitVec.ofNat 64 (4 * (r / 4)) := and_neg r 2 (by decide)
      cells [Abs.ret, h1, h2, h3, h4, test12 (show r < 257 by omega)] at hc2
      have toI : (BitVec.ofInt 64 (-((16 * (r / 16) : Nat) : Int)) = 18446744073709551600#64 + BitVec.ofInt 64 (-(i : Int))) ↔ i + 16 = 16 * (r / 16) := by
        rw [show 18446744073709551600#64 = BitVec.ofInt 64 (-16) from rfl, oI_add]
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at this
          omega
        · intro e; congr 1; omega
      simp only [toI, ofN_inj (show r < 2 ^ 64 by omega) (show 16 * (r / 16) < 2 ^ 64 by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have ck : ∀ x ∈ keep, C.r x = B0.r x := fun r hr ↦ by rw [← hk r hr, ← hB]; simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have g : Bk B0 C (p + a) (a + r) r (i + 16) := h.sixteen hi (by omega) fun x ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul]
    · exact ih _ (by omega) (i + 16) C st' rfl (by omega) (by omega) g ck (by rw [← hB]; states; cells [Abs.ret, h1]; rw [show 18446744073709551600#64 = BitVec.ofInt 64 (-16) from rfl, oI_add]; congr 1; omega) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) (by rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4]; try (first | done | rfl | adi | adr | (rw [BitVec.add_comm]; adi))) hR2 hs2
    · have ei : i + 16 = r := by omega
      exact cont C st' (ei ▸ g) ck hR2 hs2
    · refine ones hp hY e cont _ (i + 16) C st' rfl (by omega) g ck ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, shl3]; rw [← hc2.2.2]
      · rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
      · adi
    · refine fours hp hY e cont _ (i + 16) C st' rfl (by omega) (by omega) g ck ?_ ?_ ?_ ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, h1, h2, h3, h4, h5, h6, bcnt, bbx, b13, b12, t4, shl3, sub_32]
      · rw [hc2.2.2]
      · adi
      · rw [← hc2.2.2]; adi

set_option maxHeartbeats 2000000 in
/-- **The right part comes back** (179 to 251). -/
theorem back (hp : Placed code k) (hY : Z.Ok) (e : CE Z B0 p a r) {st : MachineState} (hR : Rel Z B0 m st.data) (hpc : st.pc = Host.addrOf (k + 179))
    (cont : ∀ C st', Bk B0 C (p + a) (a + r) r r → (∀ x ∈ keep0, C.r x = B0.r x) → C.r .rsi = BitVec.ofNat 64 r → Rel Z C m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs; have hbs := hY.bs; have hN := e.hN; have hNB := e.hNB; have hl := e.hl
  have t4 : BitVec.ofNat 64 r &&& 18446744073709551612#64 = BitVec.ofNat 64 (4 * (r / 4)) := and_neg r 2 (by decide)
  have t16 : BitVec.ofNat 64 r &&& 18446744073709551600#64 = BitVec.ofNat 64 (16 * (r / 16)) := and_neg r 4 (by decide)
  have er : BitVec.ofNat 64 (a + r) - BitVec.ofNat 64 a = BitVec.ofNat 64 r := by adr
  refine go (ri := 0) (A := B0.ret (k + 0)) (ls := []) hp wS (by decide +kernel) hY rfl (hR.ret _) hpc trivial trivial trivial ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, e.r13, e.cnt, er, BitVec.toNat_ofNat] at hc2
    try simp only [ofN_inj (show a + r < 2 ^ 64 by omega) (show a < 2 ^ 64 by omega)] at hc2
    generalize hB : Cells.next _ _ _ = C at hR2
    have cM : ∀ x, C.M x = B0.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]
  · have r0 : r = 0 := by omega
    have c6 : C.r .rsi = BitVec.ofNat 64 r := by rw [← hB]; states; cells [Abs.ret, e.r13, e.cnt, er]
    subst r0
    exact cont C st' ⟨fun t ht ↦ absurd ht (Nat.not_lt_zero _), fun x _ ↦ cM x⟩ (by intro r hr; rw [← hB]; simp only [keep0, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) c6 hR2 hs2
  all_goals
    have ck : ∀ x ∈ keep0, C.r x = B0.r x := fun r hr ↦ by rw [← hB]; simp only [keep0, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    have e' : CE Z C p a r := ⟨hN, hNB, hl, (ck _ (by simp [keep0])).trans e.rbx, (ck _ (by simp [keep0])).trans e.r12, (ck _ (by simp [keep0])).trans e.r13, (ck _ (by simp [keep0])).trans e.cnt⟩
    have z : Bk C C (p + a) (a + r) r 0 := ⟨fun t ht ↦ absurd ht (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
    have c6 : C.r .rsi = BitVec.ofNat 64 r := by rw [← hB]; states; cells [Abs.ret, e.r13, e.cnt, er]
    have fin : ∀ D st', Bk C D (p + a) (a + r) r r → (∀ x ∈ keep, D.r x = C.r x) → Rel Z D m st'.data → st'.pc = Host.addrOf (k + 251) → Eventually (step1 Host.exe) Q st' := fun D st' h1 h2 h3 h4 ↦
      cont D st' ⟨fun t ht ↦ (h1.v t ht).trans (cM _), fun x hx ↦ (h1.o x hx).trans (cM x)⟩ (fun x hx ↦ (h2 x (by simp only [keep0, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [keep])).trans (ck x hx)) ((h2 _ (by simp [keep])).trans c6) h3 h4
  · refine sixteens hp hY e' fin _ 0 C st' rfl rfl (by omega) z (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, e.r13, e.cnt, er, e.r12, e.rbx, t4, t16, sub_32]; try (first | done | rfl | adi | adr | (rw [oN, oI_neg]))
  · refine fours hp hY e' fin _ 0 C st' rfl rfl (by omega) z (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, e.r13, e.cnt, er, e.r12, e.rbx, t4, t16, sub_32]; try (first | done | rfl | adi | adr | (rw [oN, oI_neg]))
  · refine ones hp hY e' fin _ 0 C st' rfl (by omega) z (fun _ _ ↦ rfl) ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, e.r13, e.cnt, er, e.r12, e.rbx, t4, t16, sub_32]; try (first | done | rfl | adi | adr | (rw [oN, oI_neg]))

end

#guard_axioms back

end ProverAsm.Bus.X64.Sort.QsB.BackLess
