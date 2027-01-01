module

public import ProverAsm.Commit.X64.RebuildNext.Copy
public import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.RebuildNext.Alloc

/-!
# `Rebuild::new`'s iterator: `next` meets its contract

The three copy loops (`c80_step`, `c102_step`, `c118_step`): each pass goes to a loop with more elements done, or
returns the item. `next_meets` is the contract, from `malloc`'s.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext

set_option Elab.async false

@[expose] public section

sym_walk w80 := run code (jumpTable code) cuts c80.i c80.S
sym_walk w102 := run code (jumpTable code) cuts c102.i c102.S
sym_walk w118 := run code (jumpTable code) cuts c118.i c118.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState} {r j : Nat}

/-- The return with `next`'s postcondition, or a stop. -/
def DoneN (rt : Runtime) (S : Nat) (σ0 : RtState) (a : NextArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NextPost rt S σ0 a m0 st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st

omit [Host] in
/-- The ghosts after a pass: the elements done and the two regions `8 w` bytes on. -/
theorem pass_ghosts {w : Nat} {env : Env} {b8 b9 : BitVec 64} (h8 : env.regions[8]? = some (b8, 8 * w))
    (h9 : env.regions[9]? = some (b9, 8 * w)) (e8 : b8 = a.p + BitVec.ofNat 64 (8 * j)) {q : BitVec 64}
    (e9 : b9 = q + BitVec.ofNat 64 (8 * j)) :
    env.base 8 + BitVec.ofNat 64 (8 * w) = a.p + BitVec.ofNat 64 (8 * (j + w)) ∧
      env.base 9 + BitVec.ofNat 64 (8 * w) = q + BitVec.ofNat 64 (8 * (j + w)) := by
  rw [Env.base_eq h8, Env.base_eq h9, e8, e9, addr_add, addr_add, Nat.mul_add]
  exact ⟨rfl, rfl⟩

theorem c80_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c80 (PL rt σ0 m0 a r 16 j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => DoneN rt S σ0 a m0 st ∨ AtL k rt S σ0 a m0 r (j + 1) st) st := by
  obtain ⟨hr, hfx, hjm, hj, h37, h39, h42, h40, h41, -⟩ := hA.p
  obtain ⟨-, -, h32, -⟩ := fixD_parts hfx
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  obtain ⟨p8, p9⟩ := pass_ghosts (w := 16) (env := c80.envAt k g st.data) rfl rfl h40 h41
  have hlt : ∀ x : Nat, x ≤ r → x < 2 ^ 64 := fun x hx => by omega
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 42) (.bin .add .W64 (.lit 16) (.var 39))).eval
      (c80.envAt k g st.data) = b → (b = true ↔ 16 * (r / 16) = 16 + j) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 42) (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 39)) = b at hb
    rw [h42, h39, add_ofNat] at hb
    exact eqb_iff (by omega) (by omega) hb
  have hfull : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 32) (.var 42)).eval (c80.envAt k g st.data) = b →
      (b = true ↔ r = 16 * (r / 16)) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 32) (g 42) = b at hb
    rw [h32, h42] at hb
    exact eqb_iff (by omega) (by omega) hb
  have htest : ∀ b : Bool, (SBool.cmp .eq .W8 (.bin .and .W8 (.var 32) (.lit 12)) (.lit 0)).eval
      (c80.envAt k g st.data) = b → (b = true ↔ r % 16 < 4) := fun b hb => by
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 32) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = b at hb
    rw [h32, test12] at hb
    rw [← hb, decide_eq_true_eq]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w80 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have he : 16 * (r / 16) ≠ 16 + j := fun h => by
      have h1 := (hend _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 h1
      rw [h1] at hc1
      exact absurd hc1 (by decide)
    have hb := copy (w := 16) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 128)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .bin .add .W64 (.lit 16) (.var 39)), (40, .ptr 8 128), (41, .ptr 9 128)]
    exact .done _ (.inr ⟨16, j + 16, _, .inl rfl, by omega, to_loop (w := 16) hpre hS hA hm hpc rfl (by decide) (σ := σ)
      (lim := [(9, 0, 128)]) (by decide +kernel)
      (cov9 (w := 16) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 39) = _
        rw [h39, add_ofNat, Nat.add_comm], h42, p8, p9, hb⟩⟩)
  · have he : 16 * (r / 16) = 16 + j := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    have hrj : j + 16 = r := by have := (hfull true hc.1).mp rfl; omega
    have hb := copy (w := 16) hpre hS rfl (by decide) hA hm (lim := [(1, 0, 48), (9, 0, 128)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    rw [hrj] at hb
    exact .done _ (.inl (.inl (fin hpre hS hA hm hpc (lim := [(1, 0, 48), (9, 0, 128)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hb)))
  · have he : 16 * (r / 16) = 16 + j := by
      have hc1 := hc.2.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    have hne : r ≠ 16 * (r / 16) := fun h => absurd ((hfull false hc.2.1).mpr h) (by decide)
    have hb := copy (w := 16) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 128)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .var 42), (40, .ptr 8 128), (41, .ptr 9 128), (42, .var 32)]
    exact .done _ (.inr ⟨1, j + 16, _, .inr (.inr rfl), by omega, to_loop (w := 1) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := [(9, 0, 128)]) (by decide +kernel)
      (cov9 (w := 16) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show g 42 = _
        rw [h42, he, Nat.add_comm], by show g 32 = _; rw [h32, Nat.div_one, Nat.one_mul], p8, p9, hb⟩⟩)
  · have he : 16 * (r / 16) = 16 + j := by
      have hc1 := hc.2.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    have hge : ¬r % 16 < 4 := fun h => absurd ((htest false hc.1).mpr h) (by decide)
    have hb := copy (w := 16) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 128)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .var 42), (40, .ptr 8 128), (41, .ptr 9 128),
      (42, .bin .and .W64 (.var 32) (.lit 18446744073709551612))]
    exact .done _ (.inr ⟨4, j + 16, _, .inr (.inl rfl), by omega, to_loop (w := 4) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := [(9, 0, 128)]) (by decide +kernel)
      (cov9 (w := 16) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show g 42 = _
        rw [h42, he, Nat.add_comm], by
          show BinOp.apply .and .W64 (g 32) (BitVec.ofNat 64 18446744073709551612) = _
          rw [h32, and4_eval (by omega)], p8, p9, hb⟩⟩)

theorem c102_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c102 (PL rt σ0 m0 a r 4 j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => DoneN rt S σ0 a m0 st ∨ AtL k rt S σ0 a m0 r (j + 1) st) st := by
  obtain ⟨hr, hfx, hjm, hj, h37, h39, h42, h40, h41, -⟩ := hA.p
  obtain ⟨-, -, h32, -⟩ := fixD_parts hfx
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  obtain ⟨p8, p9⟩ := pass_ghosts (w := 4) (env := c102.envAt k g st.data) rfl rfl h40 h41
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 42) (.bin .add .W64 (.lit 4) (.var 39))).eval
      (c102.envAt k g st.data) = b → (b = true ↔ 4 * (r / 4) = 4 + j) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 42) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 39)) = b at hb
    rw [h42, h39, add_ofNat] at hb
    exact eqb_iff (by omega) (by omega) hb
  have hfull : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 32) (.var 42)).eval (c102.envAt k g st.data) = b →
      (b = true ↔ r = 4 * (r / 4)) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 32) (g 42) = b at hb
    rw [h32, h42] at hb
    exact eqb_iff (by omega) (by omega) hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w102 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have he : 4 * (r / 4) ≠ 4 + j := fun h => by
      have h1 := (hend _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 h1
      rw [h1] at hc1
      exact absurd hc1 (by decide)
    have hb := copy (w := 4) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 32)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .bin .add .W64 (.lit 4) (.var 39)), (40, .ptr 8 32), (41, .ptr 9 32)]
    exact .done _ (.inr ⟨4, j + 4, _, .inr (.inl rfl), by omega, to_loop (w := 4) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := [(9, 0, 32)]) (by decide +kernel)
      (cov9 (w := 4) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 39) = _
        rw [h39, add_ofNat, Nat.add_comm], h42, p8, p9, hb⟩⟩)
  · have he : 4 * (r / 4) = 4 + j := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    have hne : r ≠ 4 * (r / 4) := fun h => by
      have h1 := (hfull _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 h1
      rw [h1] at hc1
      exact absurd hc1 (by decide)
    have hb := copy (w := 4) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 32)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .var 42), (40, .ptr 8 32), (41, .ptr 9 32), (42, .var 32)]
    exact .done _ (.inr ⟨1, j + 4, _, .inr (.inr rfl), by omega, to_loop (w := 1) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := [(9, 0, 32)]) (by decide +kernel)
      (cov9 (w := 4) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show g 42 = _
        rw [h42, he, Nat.add_comm], by show g 32 = _; rw [h32, Nat.div_one, Nat.one_mul], p8, p9, hb⟩⟩)
  · have he : 4 * (r / 4) = 4 + j := by
      have hc1 := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact (hend true hc1).mp rfl
    have hrj : j + 4 = r := by
      have hc1 := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      have := (hfull true hc1).mp rfl
      omega
    have hb := copy (w := 4) hpre hS rfl (by decide) hA hm (lim := [(1, 0, 48), (9, 0, 32)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) false (by decide +kernel)
    rw [hrj] at hb
    exact .done _ (.inl (.inl (fin hpre hS hA hm hpc (lim := [(1, 0, 48), (9, 0, 32)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hb)))

theorem c118_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c118 (PL rt σ0 m0 a r 1 j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => DoneN rt S σ0 a m0 st ∨ AtL k rt S σ0 a m0 r (j + 1) st) st := by
  obtain ⟨hr, hfx, hjm, hj, h37, h39, h42, h40, h41, -⟩ := hA.p
  obtain ⟨-, -, h32, -⟩ := fixD_parts hfx
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  obtain ⟨p8, p9⟩ := pass_ghosts (w := 1) (env := c118.envAt k g st.data) rfl rfl h40 h41
  rw [Nat.div_one, Nat.one_mul] at hj
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 32) (.bin .add .W64 (.var 39) (.lit 1))).eval
      (c118.envAt k g st.data) = b → (b = true ↔ r = j + 1) := fun b hb => by
    change CmpOp.apply .eq .W64 (g 32) (BinOp.apply .add .W64 (g 39) (BitVec.ofNat 64 1)) = b at hb
    rw [h32, h39, add_ofNat] at hb
    exact eqb_iff (by omega) (by omega) hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w118 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have he : r ≠ j + 1 := fun h => by
      have h1 := (hend _ rfl).mpr h
      have hc1 := hc.1
      simp only [SBool.eval] at hc1 h1
      rw [h1] at hc1
      exact absurd hc1 (by decide)
    have hb := copy (w := 1) hpre hS rfl (by decide) hA hm (lim := [(9, 0, 8)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) true (by decide +kernel)
    let σ : List (Nat × Sym) := [(39, .bin .add .W64 (.var 39) (.lit 1)), (40, .ptr 8 8), (41, .ptr 9 8)]
    exact .done _ (.inr ⟨1, j + 1, _, .inr (.inr rfl), by omega, to_loop (w := 1) hpre hS hA hm hpc rfl (by decide)
      (σ := σ) (lim := [(9, 0, 8)]) (by decide +kernel)
      (cov9 (w := 1) rfl (by decide) hA (by decide +kernel) (by decide +kernel))
      ⟨hr, fixD_kept hfx (by decide), by omega, by omega, h37, by
        show BinOp.apply .add .W64 (g 39) (BitVec.ofNat 64 1) = _
        rw [h39, add_ofNat], h42, p8, p9, hb⟩⟩)
  · have hrj : j + 1 = r := by
      have hc1 := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at hc1
      exact ((hend true hc1).mp rfl).symm
    have hb := copy (w := 1) hpre hS rfl (by decide) hA hm (lim := [(1, 0, 48), (9, 0, 8)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) true (by decide +kernel)
    rw [hrj] at hb
    exact .done _ (.inl (.inl (fin hpre hS hA hm hpc (lim := [(1, 0, 48), (9, 0, 8)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hb)))

/-- **The copy loops** reach the return. -/
theorem loops (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) :
    ∀ n j st, r - j = n → AtL k rt S σ0 a m0 r j st → Eventually (step1 Host.exe) (DoneN rt S σ0 a m0) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro j st hn ⟨w, j', g, hw, hjj, hA⟩
    have hlt : j' < r := by
      rcases hw with rfl | rfl | rfl
      · have := hA.p.2.2.2.1; omega
      · have := hA.p.2.2.2.1; omega
      · have := hA.p.2.2.2.1; omega
    have hstep : Eventually (step1 Host.exe) (fun st =>
        DoneN rt S σ0 a m0 st ∨ AtL k rt S σ0 a m0 r (j' + 1) st) st := by
      rcases hw with rfl | rfl | rfl
      · exact c80_step hp hpre hS hA
      · exact c102_step hp hpre hS hA
      · exact c118_step hp hpre hS hA
    refine Eventually.bind hstep fun st h => ?_
    rcases h with h | h
    · exact .done _ h
    · exact ih (r - (j' + 1)) (by omega) (j' + 1) st rfl h

/-- **`next` of `Rebuild::new`'s iterator meets its contract**, with `malloc`'s for `Sr` bytes of stack and `Sr + 80`
bytes for `next`. -/
theorem next_meets (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S) :
    NextSpec rt S := by
  intro σ0 a m0 hpre
  have hS : 80 ≤ S := by omega
  have hl : Kraken.label! nextLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (c0_step hp hpre hS) fun st h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ (.inl h)
  refine Eventually.bind (run_known hp hpre hS h) fun st h => ?_
  rcases h with h | ⟨r, g, hr, h⟩
  · exact .done _ (.inr h)
  refine Eventually.bind (c42_step hp hmal hSr hpre hr h) fun st ⟨g, h⟩ => ?_
  refine Eventually.bind (c60_step hp hpre hS hr h) fun st h => ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  · exact loops hp hpre hS _ 0 st rfl h

end

#guard_axioms next_meets

end

end ProverAsm.Commit.X64.RebuildNext
