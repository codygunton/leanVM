module

public import ProverAsm.Whir.Rec.Commit.SumBase
public import ProverAsm.Whir.Rec.Commit.Walks5
import all ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the sum of the threads' slots

`slots_sum` (3074 to 3193): the slots are added and their block is freed.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.X64.RecDrain (OptEAt slotAddr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the sum: the region read, R14, the slots' block, their number, RCX, RAX, the sum, two slots. -/
def gS (m0 : MachineData) (n : Nat) (q r14 buf rcx rax : BitVec 64) (y : E) (w w' : Fin 4 → BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 25 => BitVec.ofNat 64 n
  | 26 => r14
  | 27 => buf
  | 30 => q
  | 33 => rcx
  | 37 => BitVec.ofNat 64 n
  | 40 => ew y 0
  | 41 => ew y 1
  | 42 => ew y 2
  | 43 => rax
  | 50 => w 0
  | 51 => w 1
  | 52 => w 2
  | 53 => w 3
  | 54 => w' 0
  | 55 => w' 1
  | 56 => w' 2
  | 57 => w' 3
  | _ => 0

/-- The words that the sum and the sending keep in registers. -/
structure SumRegs (m0 : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = fr m0 336
  r12 : reg st.data .r12 = 1#64
  r15 : reg st.data .r15 = fr m0 3136

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {buf : BitVec 64} {n : Nat} {vs : Nat → Option E}

/-- **The state in the loop over pairs** (3101), and after it. -/
structure PairAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem)
    (own : List (BitVec 64 × Nat)) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (buf : BitVec 64) (n : Nat) (vs : Nat → Option E) (i : Nat) (st : MachineState) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' own [] st.data
  regs : SumRegs m0 st
  rax : reg st.data .rax = off buf (128 * (2 * i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 * (n / 2) - 2 * i)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (128 * (n - 1))
  rbp : reg st.data .rbp = ew (optSum vs (2 * i)) 0
  r11 : reg st.data .r11 = ew (optSum vs (2 * i)) 1
  r13 : reg st.data .r13 = ew (optSum vs (2 * i)) 2

theorem slot_read {d : DataMem} (hb : (buf, 128 * n) ∈ own) (hs : OwnSame own d1 d) (hv : ∀ i < n, OptEAt d1 (off buf (128 * i)) (vs i) ∧ Mapped d1 (off buf (128 * i)) 32) {i : Nat} (hi : i < n) :
    ∃ t w0 w1 w2, SlotAt d (off buf (128 * i)) (vs i) t w0 w1 w2 := by
  obtain ⟨t, w0, w1, w2, h⟩ := slotAt_of (hv i hi).1 (hv i hi).2
  exact ⟨t, w0, w1, w2, h.keep ((Eqs.ofOwn hs (.inr ⟨_, hb, rfl, Nat.le_refl _⟩)).sub (by omega))⟩

/-- **The loop over pairs.** -/
theorem pairs_loop (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hb : (buf, 128 * n) ∈ own) (hn : n < 2 ^ 57) (hv : ∀ i < n, OptEAt d1 (off buf (128 * i)) (vs i) ∧ Mapped d1 (off buf (128 * i)) 32) {R : MachineState → Prop}
    (cont : ∀ st', PairAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n vs (n / 2) st' → st'.pc = Host.addrOf (k + 3120) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (r i : Nat) (st : MachineState), i + r = n / 2 → 0 < r → PairAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n vs i st → st.pc = Host.addrOf (k + 3101) → Reaches s0 st →
      Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero => intro i st _ h0; omega
  | succ r ih =>
    intro i st hir _ hP hpc hr
    have hk := hP.mid.kept
    have hi : 2 * i + 1 < n := by omega
    obtain ⟨t, w0, w1, w2, h1⟩ := slot_read hb hP.mid.same hv (i := 2 * i) (by omega)
    obtain ⟨t', v0, v1, v2, h2⟩ := slot_read hb hP.mid.same hv (i := 2 * i + 1) hi
    have e2 : ∀ o, off (off buf (128 * (2 * i + 1))) o = off (off buf (128 * (2 * i))) (128 + o) := fun o ↦ by
      unfold off
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega
    have e0 : off buf (128 * (2 * i + 1)) = off (off buf (128 * (2 * i))) 128 := by
      have := e2 0
      unfold off at this ⊢
      rwa [BitVec.add_zero] at this
    have hro := own_readOk H hAr hS hk (o := 128 * (2 * i)) (n := 256) hb (by decide) (by omega)
    have hA : Reads atS2 recFrame 8 S m0 st.data.dmem (gS m0 n (off buf (128 * (2 * i))) 0 buf (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) 0 (optSum vs (2 * i)) ![t, w0, w1, w2] ![t', v0, v1, v2]) [(off buf (128 * (2 * i)), 256)] :=
      reads1 rfl rfl rfl hro
    -- one pair, whatever the tags are
    have step : ∀ {lf : Leaf} {st' : MachineState} (e0 e1 e2 : Sym), lf.Holds (atS2.envAt k (gS m0 n (off buf (128 * (2 * i))) 0 buf (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) 0 (optSum vs (2 * i)) ![t, w0, w1, w2] ![t', v0, v1, v2]) st.data) k st' →
        lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [] = true → lf.S.reg .rbx = some (.reg .rbx) → lf.S.reg .r12 = some (.reg .r12) → lf.S.reg .r14 = some (.reg .r14) → lf.S.reg .r15 = some (.reg .r15) →
        lf.S.reg .rax = some (.ptr 1 256) → lf.S.reg .rcx = some (.bin .add .W64 (.lit 18446744073709551614) (.var 33)) → lf.S.reg .rbp = some e0 → lf.S.reg .r11 = some e1 → lf.S.reg .r13 = some e2 →
        e0.eval (atS2.envAt k (gS m0 n (off buf (128 * (2 * i))) 0 buf (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) 0 (optSum vs (2 * i)) ![t, w0, w1, w2] ![t', v0, v1, v2]) st.data) = ew (optSum vs (2 * (i + 1))) 0 →
        e1.eval (atS2.envAt k (gS m0 n (off buf (128 * (2 * i))) 0 buf (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) 0 (optSum vs (2 * i)) ![t, w0, w1, w2] ![t', v0, v1, v2]) st.data) = ew (optSum vs (2 * (i + 1))) 1 →
        e2.eval (atS2.envAt k (gS m0 n (off buf (128 * (2 * i))) 0 buf (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) 0 (optSum vs (2 * i)) ![t, w0, w1, w2] ![t', v0, v1, v2]) st.data) = ew (optSum vs (2 * (i + 1))) 2 →
        PairAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n vs (i + 1) st' := by
      intro lf st' x0 x1 x2 hl f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v0 v1 v2
      obtain ⟨hM, rg, -⟩ := leafR H hAr hS hk hA hl (f' := recFrame) (o := 8) f1 (by omega) (lim := []) f2 (by decide)
      refine ⟨hP.mid.trans hM, ⟨(rg _ f3).trans hP.regs.rbx, (rg _ f4).trans hP.regs.r12, (rg _ f6).trans hP.regs.r15⟩, ?_, ?_, (rg _ f5).trans hP.r14, (rg _ f9).trans v0, (rg _ f10).trans v1, (rg _ f11).trans v2⟩
      · refine (rg _ f7).trans ((eval1 hA 256).trans ?_)
        unfold off
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      · refine (rg _ f8).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (BitVec.ofNat 64 (2 * (n / 2) - 2 * i)) = _
        rw [ProverAsm.Commit.X64.Keep.add_nat]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    have cnt : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (BitVec.ofNat 64 (2 * (n / 2) - 2 * i))) (BitVec.ofNat 64 0) = b → b = decide (r = 0) := fun b h ↦ by
      rw [ProverAsm.Commit.X64.Keep.add_nat, show BitVec.ofNat 64 (18446744073709551614 + (2 * (n / 2) - 2 * i)) = BitVec.ofNat 64 (2 * r) from by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
      rw [← h]
      congr 1
      exact propext (by omega)
    have sum2 : optSum vs (2 * (i + 1)) = optSum vs (2 * i) + (vs (2 * i)).getD 0 + (vs (2 * i + 1)).getD 0 := rfl
    have next : ∀ {st' : MachineState}, PairAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n vs (i + 1) st' → (r = 0 ∧ st'.pc = Host.addrOf (k + 3120) ∨ r ≠ 0 ∧ st'.pc = Host.addrOf (k + 3101)) → Reaches s0 st' →
        Eventually (step1 Host.exe) R st' := by
      intro st' hP' hpc' hr'
      rcases hpc' with ⟨h0, h⟩ | ⟨h0, h⟩
      · have : i + 1 = n / 2 := by omega
        exact cont st' (this ▸ hP') h hr'
      · exact ih (i + 1) st' (by omega) (by omega) hP' h hr'
    have z0 : ∀ x : BitVec 64, x ^^^ 0#64 = x := fun x ↦ BitVec.xor_zero
    refine walk1 H hAr hS hp hk wS2 hA rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr ?_
    · intro p hp'
      simp only [atS2, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, hP.rax⟩)
      · exact .inr (.inr hP.rcx)
      · exact .inr (.inr hP.r11)
      · exact .inr (.inr hP.rbp)
      · exact .inr (.inr hP.r13)
    · intro w hw
      have oz : off (off buf (128 * (2 * i))) 0 = off buf (128 * (2 * i)) := BitVec.add_zero _
      simp only [atS2, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr ⟨rfl, by decide, by rw [oz]; exact h1.tag⟩
      · exact .inr ⟨rfl, by decide, h1.h0⟩
      · exact .inr ⟨rfl, by decide, h1.h1⟩
      · exact .inr ⟨rfl, by decide, h1.h2⟩
      · exact .inr ⟨rfl, by decide, by rw [← e0]; exact h2.tag⟩
      · exact .inr ⟨rfl, by decide, by have := h2.h0; rwa [e2] at this⟩
      · exact .inr ⟨rfl, by decide, by have := h2.h1; rwa [e2] at this⟩
      · exact .inr ⟨rfl, by decide, by have := h2.h2; rwa [e2] at this⟩
    have c50 : ∀ b, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sym.bytesOf t 0 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → (b = true ∧ vs (2 * i) = none) ∨ (b = false ∧ ∃ x, vs (2 * i) = some x ∧ w0 = ew x 0 ∧ w1 = ew x 1 ∧ w2 = ew x 2) := fun b h ↦ by
      rcases h1.val with ⟨e, rfl⟩ | ⟨x, e, rfl, e'⟩
      · exact .inl ⟨h.symm.trans tag_none, e⟩
      · exact .inr ⟨h.symm.trans tag_some, x, e, e'⟩
    have c54 : ∀ b, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sym.bytesOf t' 0 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → (b = true ∧ vs (2 * i + 1) = none) ∨ (b = false ∧ ∃ x, vs (2 * i + 1) = some x ∧ v0 = ew x 0 ∧ v1 = ew x 1 ∧ v2 = ew x 2) := fun b h ↦ by
      rcases h2.val with ⟨e, rfl⟩ | ⟨x, e, rfl, e'⟩
      · exact .inl ⟨h.symm.trans tag_none, e⟩
      · exact .inr ⟨h.symm.trans tag_some, x, e, e'⟩
    have r0 : ∀ {b : Bool}, b = decide (r = 0) → (b = true → r = 0) ∧ (b = false → r ≠ 0) := fun h ↦ by subst h; simp
    refine ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · have hr0 := (r0 (cnt true hl.2.1.1)).1 rfl
      have g2 : vs (2 * i + 1) = none := (c54 true hl.2.1.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      have g1 : vs (2 * i) = none := (c50 true hl.2.1.2.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show ew (optSum vs (2 * i)) 0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])
        (by
          show ew (optSum vs (2 * i)) 1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])
        (by
          show ew (optSum vs (2 * i)) 2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])) (.inl ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt false hl.2.1.1)).2 rfl
      have g2 : vs (2 * i + 1) = none := (c54 true hl.2.1.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      have g1 : vs (2 * i) = none := (c50 true hl.2.1.2.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show ew (optSum vs (2 * i)) 0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])
        (by
          show ew (optSum vs (2 * i)) 1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])
        (by
          show ew (optSum vs (2 * i)) 2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64])) (.inr ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt true hl.2.1.1)).1 rfl
      obtain ⟨y, g2, q0, q1, q2⟩ := (c54 false hl.2.1.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      have g1 : vs (2 * i) = none := (c50 true hl.2.1.2.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) v0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q0])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) v1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q1])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) v2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q2])) (.inl ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt false hl.2.1.1)).2 rfl
      obtain ⟨y, g2, q0, q1, q2⟩ := (c54 false hl.2.1.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      have g1 : vs (2 * i) = none := (c50 true hl.2.1.2.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) v0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q0])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) v1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q1])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) v2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, q2])) (.inr ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt true hl.2.1.1)).1 rfl
      have g2 : vs (2 * i + 1) = none := (c54 true hl.2.1.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      obtain ⟨x, g1, p0, p1, p2⟩ := (c50 false hl.2.1.2.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) w0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p0])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) w1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p1])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) w2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p2])) (.inl ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt false hl.2.1.1)).2 rfl
      have g2 : vs (2 * i + 1) = none := (c54 true hl.2.1.2.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
      obtain ⟨x, g1, p0, p1, p2⟩ := (c50 false hl.2.1.2.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) w0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p0])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) w1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p1])
        (by
          show BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) w2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p2])) (.inr ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt true hl.2.1.1)).1 rfl
      obtain ⟨y, g2, q0, q1, q2⟩ := (c54 false hl.2.1.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      obtain ⟨x, g1, p0, p1, p2⟩ := (c50 false hl.2.1.2.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) w0) v0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p0, q0])
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) w1) v1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p1, q1])
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) w2) v2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p2, q2])) (.inl ⟨hr0, hl.2.2⟩) hr'
    · have hr0 := (r0 (cnt false hl.2.1.1)).2 rfl
      obtain ⟨y, g2, q0, q1, q2⟩ := (c54 false hl.2.1.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      obtain ⟨x, g1, p0, p1, p2⟩ := (c50 false hl.2.1.2.2.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
      exact next (step _ _ _ hl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 0) w0) v0 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p0, q0])
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 1) w1) v1 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p1, q1])
        (by
          show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ew (optSum vs (2 * i)) 2) w2) v2 = _
          rw [sum2, g1, g2]
          simp only [Option.getD_none, Option.getD_some, ew_add, ew_zero, z0, xor64, p2, q2])) (.inr ⟨hr0, hl.2.2⟩) hr'

end

end

end ProverAsm.Whir.Rec.Commit
